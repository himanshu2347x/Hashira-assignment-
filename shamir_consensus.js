const fs = require("fs");

// ---------------- BigInt helpers ----------------
function mod(a, p) {
    let r = a % p;
    return r < 0n ? r + p : r;
}

function egcd(a, b) {
    if (b === 0n) return [a, 1n, 0n];
    const [g, x1, y1] = egcd(b, a % b);
    return [g, y1, x1 - (a / b) * y1];
}

function modInv(a, p) {
    a = mod(a, p);
    const [g, x] = egcd(a, p);
    if (g !== 1n) throw new Error("No inverse exists (g != 1) -- modulus may divide value.");
    return mod(x, p);
}

// Parse large integer string in arbitrary base into BigInt
function parseBigIntFromBase(str, base) {
    str = str.trim().toLowerCase();
    if (str.length === 0) return 0n;
    const b = BigInt(base);
    let acc = 0n;
    for (let i = 0; i < str.length; i++) {
        const ch = str[i];
        let digit;
        if (ch >= '0' && ch <= '9') digit = ch.charCodeAt(0) - 48;
        else if (ch >= 'a' && ch <= 'z') digit = 10 + (ch.charCodeAt(0) - 97);
        else throw new Error(`Invalid character ${ch} in number`);
        if (digit >= base) throw new Error(`Digit '${ch}' >= base ${base}`);
        acc = acc * b + BigInt(digit);
    }
    return acc;
}

// Lagrange interpolation at x = 0 (mod p)
function lagrangeInterpolateAtZero(points, p) {
    // points: array of [x(BigInt), y(BigInt)]
    const k = points.length;
    let secret = 0n;
    for (let i = 0; i < k; i++) {
        const xi = mod(points[i][0], p);
        const yi = mod(points[i][1], p);
        let num = 1n;
        let den = 1n;
        for (let j = 0; j < k; j++) {
            if (i === j) continue;
            const xj = mod(points[j][0], p);
            num = mod(num * mod(-xj, p), p);     // (0 - xj)
            den = mod(den * mod(xi - xj, p), p);
        }
        const li0 = mod(num * modInv(den, p), p);
        secret = mod(secret + yi * li0, p);
    }
    return secret;
}

// Solve linear system (square) A x = b mod p using Gaussian elimination
function gaussSolveMod(A, b, p) {
    const n = A.length;
    const m = A[0].length;
    // build augmented matrix
    const M = Array.from({ length: n }, (_, i) =>
        A[i].map((v) => mod(v, p)).concat([mod(b[i], p)])
    );

    let row = 0;
    for (let col = 0; col < m && row < n; col++) {
        // find pivot
        let sel = -1;
        for (let i = row; i < n; i++) {
            if (M[i][col] !== 0n) { sel = i; break; }
        }
        if (sel === -1) continue;
        // swap
        [M[row], M[sel]] = [M[sel], M[row]];
        const inv = modInv(M[row][col], p);
        // normalize row
        for (let j = col; j <= m; j++) M[row][j] = mod(M[row][j] * inv, p);
        // eliminate others
        for (let i = 0; i < n; i++) {
            if (i === row) continue;
            if (M[i][col] === 0n) continue;
            const factor = M[i][col];
            for (let j = col; j <= m; j++) {
                M[i][j] = mod(M[i][j] - factor * M[row][j], p);
            }
        }
        row++;
    }

    // Extract solution (assuming unique solution)
    const x = Array(m).fill(0n);
    for (let i = 0; i < n; i++) {
        let lead = -1;
        for (let j = 0; j < m; j++) {
            if (M[i][j] === 1n) { lead = j; break; }
            if (M[i][j] !== 0n) break; // this row might be all zeros if underdetermined
        }
        if (lead !== -1) x[lead] = M[i][m];
    }
    return x;
}

// Build polynomial coefficients of degree < k from k points using Vandermonde solve
function polynomialCoefficientsFromKPoints(points, k, p) {
    // points length should be >= k; we'll take first k
    const pts = points.slice(0, k);
    const A = [];
    const b = [];
    for (let i = 0; i < k; i++) {
        const xi = mod(pts[i][0], p);
        const row = [];
        let xp = 1n;
        for (let d = 0; d < k; d++) {
            row.push(xp);
            xp = mod(xp * xi, p);
        }
        A.push(row);
        b.push(mod(pts[i][1], p));
    }
    return gaussSolveMod(A, b, p); // returns [a0, a1, ..., a_{k-1}]
}

// combinations generator (indexes of array)
function* combinations(arr, k, start = 0, cur = []) {
    if (cur.length === k) {
        yield cur.slice();
        return;
    }
    for (let i = start; i < arr.length; i++) {
        cur.push(arr[i]);
        yield* combinations(arr, k, i + 1, cur);
        cur.pop();
    }
}

// ---------------- Main reconstructor ----------------
function reconstructConsensus(jsonInput) {
    const n = jsonInput.keys.n;
    const k = jsonInput.keys.k;
    if (n < k) throw new Error("n < k in input");

    // Parse shares: x = BigInt(keyIndex), y = parsed BigInt value
    const shares = [];
    for (let i = 1; i <= n; i++) {
        const obj = jsonInput[String(i)];
        if (!obj) throw new Error(`Missing share for key ${i}`);
        const base = Number(obj.base);
        const sval = String(obj.value);
        const y = parseBigIntFromBase(sval, base);
        shares.push([BigInt(i), y]); // x uses the JSON key index
    }

    // Use a large prime modulus (must be > any y). 2^521-1 is a safe Mersenne prime for our sizes.
    const p = (1n << 521n) - 1n;

    // Tally secrets from all k-subsets
    const freq = new Map(); // secret (string) -> count
    const exampleSubset = new Map(); // secret -> one subset that produced it

    for (const subset of combinations(shares, k)) {
        try {
            const s = lagrangeInterpolateAtZero(subset, p);
            const key = s.toString();
            freq.set(key, (freq.get(key) || 0) + 1);
            if (!exampleSubset.has(key)) exampleSubset.set(key, subset);
        } catch (e) {
            // skip bad subset (e.g., singular)
        }
    }

    if (freq.size === 0) throw new Error("Failed to reconstruct secret from any k-subset");

    // pick most frequent secret
    let bestSecret = null;
    let bestCount = -1;
    for (const [kstr, cnt] of freq.entries()) {
        if (cnt > bestCount) { bestSecret = kstr; bestCount = cnt; }
    }
    const secret = BigInt(bestSecret);

    // Reconstruct polynomial coefficients from one winning subset (size k)
    const winningSubset = exampleSubset.get(bestSecret);
    const coeffs = polynomialCoefficientsFromKPoints(winningSubset, k, p); // a0..a_{k-1}

    // Verify all shares
    const badShareKeys = [];
    for (let i = 0; i < shares.length; i++) {
        const [x, y] = shares[i];
        // evaluate P(x)
        let val = 0n;
        let xp = 1n;
        for (const a of coeffs) {
            val = mod(val + mod(a * xp, p), p);
            xp = mod(xp * mod(x, p), p);
        }
        if (mod(val, p) !== mod(y, p)) {
            badShareKeys.push(String(Number(x))); // human-readable JSON key
        }
    }

    return {
        secretDecimal: secret.toString(),
        secretHex: "0x" + secret.toString(16),
        badShares: badShareKeys,
        coeffs: coeffs.map(c => c.toString())
    };
}

// ---------------- Run if main ----------------
if (require.main === module) {
    const inputFile = process.argv[2] || "input.json";
    const text = fs.readFileSync(inputFile, "utf8");
    const jsonInput = JSON.parse(text);
    try {
        const out = reconstructConsensus(jsonInput);
        console.log("Recovered secret (decimal):", out.secretDecimal);
        console.log("Recovered secret (hex):", out.secretHex);
        console.log("Incorrect shares (JSON keys):", out.badShares);
        // optional: print polynomial coeffs
        // console.log("Polynomial coeffs a0..a_{k-1} (decimal):", out.coeffs);
    } catch (err) {
        console.error("ERROR:", err.message);
    }
}
