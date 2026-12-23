# Third-Party Notices and Upstream Attributions

The Lean 4 formalization in `upper-bound-lean/` adapts MIT-licensed upstream developments of the Schrijver–Seymour–Winkler ring loading upper bound:

1. **Jing Qian (2026)**, *An upper bound below $L^* + (5/4)D$ for the ring loading problem* (`19999/16000`),
   <https://github.com/Civitasmass/ring-loading-19999-16000/tree/0e56915bec39fc3b897e75741e1ed1579b70dfee>
   (Palomar registration `PALOMAR-2026-12-15-000068`, version 1).
   Licensed under the MIT License (`Copyright (c) 2026 Jing Qian`).
   Source of the two-reference normalization, splice estimates, odd-cycle lifting, and base `C95` scaffolding.

2. **Jiarui Xu (2026)**, *A 249/200 rounding bound for ring loading* (`Q = 50`),
   <https://github.com/kryptonite309/ring-loading-249-200/tree/1afd7f6fb730e2bd20ca6e2954052c04d800def7>.
   Licensed under the MIT License (`Copyright (c) 2026 Jiarui Xu`, per upstream `LICENSE`).
   Source of the winding argument, physical cycle routing reduction (`C95/Routing.lean`), and `C95/Interval.lean` structure.

3. **Zichao Wei (2026)**, *A 229/184 upper bound for the ring loading constant* (`Q = 46`),
   <https://github.com/exusiaiwei/ring-loading-lean/tree/d9ee47ec60e3b099c8bc447f4b669815b911259a>
   (Palomar registration `PALOMAR-2026-12-19-000227`, version 1).
   Licensed under the MIT License (`Copyright (c) 2026 Zichao Wei`, per upstream `LICENSE`).
   Source of the split-budget winding development and modular `C95/Turn*.lean` decomposition adapted in this package to `Q = 45` (`56/45`).
