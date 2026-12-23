# Schrijver–Seymour–Winkler Ring Loading Constant (`C_95 <= 56/45`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving the rational upper bound

$$C_{95} \le \frac{56}{45} = 1.244444\ldots$$

for the Schrijver–Seymour–Winkler ring loading sequence constant (constant `95a` in [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems/blob/main/constants/95a.md)), together with the simultaneous edgewise cycle rounding bound $(56/45)D$; the infimum is attained and lies in $[9/8, 56/45]$. This lowers the `229/184` upper bound of Zichao Wei (`PALOMAR-2026-12-19-000227`, December 2026) by $229/184 - 56/45 = 1/8280$ ($\approx 1.2 \times 10^{-4}$).

## Contents

| Directory | Bound | Main Theorems | Comparator Config |
| :--- | :--- | :--- | :--- |
| [`upper-bound-lean/`](upper-bound-lean/) | $C_{95} \le 56/45$ | `RingLoading.discrepancy_bound`, `RingLoading.round_edges`, `RingLoading.catalogue_interval` | `upper-bound-lean/comparator.json` |

See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for the mathematical statements, upstream provenance, proof architecture, scope, and build instructions.

## Building

```bash
cd upper-bound-lean
lake exe cache get
lake build
lake build AxiomAudit
```

## AI Assistance

Prepared with AI assistance.

---

## License

Portions Copyright (c) 2026 Jing Qian, Jiarui Xu, and Zichao Wei; Q = 45 modifications Copyright (c) 2026 G. Du. Licensed under the [MIT License](LICENSE). See [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) for upstream attributions.
