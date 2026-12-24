# Formal Proof of R. J. Mathar's Recurrence Conjecture for OEIS A351933

This repository contains a standalone, kernel-verified **Lean 4** proof of R. J. Mathar's 2022 recurrence conjecture for [OEIS A351933](https://oeis.org/A351933) (*Expansion of e.g.f. $\exp(x / (1 - x^2/2))$*, authored by Seiichi Manyama, Feb 26 2022).

## Theorem Proved

OEIS A351933 is defined by $a(0) = 1$ and, for $n \ge 1$,
$$a(n) = \sum_{k=0}^{\lfloor (n-1)/2 \rfloor} \frac{(2k+1)!}{2^k} \binom{n-1}{2k} a(n - 1 - 2k).$$

**Conjecture (R. J. Mathar, Mar 09 2022):** For all $n \ge 4$,
$$4a(n) - 4a(n-1) - 4(n-1)(n-2)a(n-2) - 2(n-1)(n-2)a(n-3) + (n-1)(n-2)(n-3)(n-4)a(n-4) = 0.$$

In `A351933_Recurrence_Proof.lean`, this statement is formalized and proved as `A351933Proof.a351933_mathar_conjecture` for every natural number $n \ge 4$.

## Proof Outline

Let $T(m, k) = \frac{(2k+1)!}{2^k} \binom{m}{2k} a(m - 2k)$. From the two-step binomial absorption identity,
$$2(2k+1)\,T(m+2, k+1) = (2k+3)(m+2)(m+1)\,T(m, k).$$
Combining this step relation for $(m+2, k+1)$ and $(m, k)$ yields the pointwise cancellation identity for every $m, k \ge 0$:
$$4\,T(m+4, k+2) + (m+4)(m+3)(m+2)(m+1)\,T(m, k) = 4(m+4)(m+3)\,T(m+2, k+1).$$
Summing over $k = 0, \dots, \lfloor r/2 \rfloor$ (with $n = r + 5$) and separating the $k = 0$ and $k = 1$ boundary terms gives the exact recurrence for all $n \ge 5$; the base case $n = 4$ is checked directly by kernel reduction.

## Verification

No Mathlib or external dependencies are required. The proof uses only core Lean 4 (`sorry`-free, `native_decide`-free).

```bash
lean A351933_Recurrence_Proof.lean
```

Verified with **Lean 4.37.1** (`x86_64-unknown-linux-gnu`):
- Compilation time: ~2.0 seconds, exit code `0`, zero warnings.
- `#print axioms A351933Proof.a351933_mathar_conjecture` reports only standard axioms: `[propext, Classical.choice, Quot.sound]`.
- Initial terms $a(0)\dots a(7) = 1, 1, 1, 4, 13, 61, 331, 1996$ are kernel-checked in the same file.

## AI Assistance Disclosure

The proof discovery and Lean 4 formalization were carried out by Hirofumi Nakano with AI assistance (Gemini). All claims are mechanically verified by the Lean 4 kernel without `sorry` or `native_decide`.
