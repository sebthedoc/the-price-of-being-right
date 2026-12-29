# Problem 292: Kislitsyn-Fredman-Linial 1/3-2/3 conjecture (certificate-free exponential small-range upgrade)

- Status: solved in part (`part`, `math.CO`/`math.PR`, Sig 5/5)
- Source: S. S. Kislitsyn (Sibirsk. Mat. Zh. 9, 1968, 553-558), M. L. Fredman (Theoret. Comput. Sci. 1, 1976, 355-361), N. Linial (SIAM J. Comput. 13, 1984, 795-801); benchmark theorem upgraded: M. Aires, S. H. Chan, I. Pak, and G. Panova, "Breaking the Infinite Barrier in the 1/3-2/3 Conjecture", `arXiv:2609.30888v2` (28 Oct 2026), Theorem 1.3
- Edition: `v53.228`
- Verification: independently audited in `swarm6/gate/kislitsyn-1968/GATE.md` (verdict `PASS`, 30 December 2026; ledger `V-11339`). No Lean 4 formalisation yet.

## Files

- `PROOF.md`: literature audit through 29 December 2026 (including transparent disclosure of December 2026 Hexagon Math computer-assisted preprints `hexagon:2612.01981`, `hexagon:2612.02085`, and `hexagon:2612.03278`) and complete, certificate-free proof of the exponential upgrade to Theorem 1.3 of `arXiv:2609.30888v2` for all `D >= 2`, including the D = 2 Case C degree-saturation supplement and the sharper fiber bound remark.
- `verify_theorem13_upgrade.py`: computational verification script checking the chord-bound inequalities, `eta_D' < 1 / (6 (D + 1))`, `R / S < 0.1`, and `C_BFT - eta_D' > 1/4` for `D in {2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 20}`, plus exact enumeration checks on 400 random posets (n in [4, 7]). Run with `python3 verify_theorem13_upgrade.py` (exits 0).

## Summary

The 1968 Kislitsyn-Fredman-Linial 1/3-2/3 conjecture asks whether every finite nonchain poset P contains two elements x, y with comparison probability P[f(x) < f(y)] in [1/3, 2/3] over uniform linear extensions.

As of 29 December 2026, the literature status is split: on journals and arXiv alone, `arXiv:2609.30888v2` (Aires, Chan, Pak, Panova, 28 Oct 2026) remains the strongest general lower bound (`delta(P) >= C_BFT + epsilon`, `C_BFT = (5 - sqrt(5))/10`), while three December 2026 Hexagon Math preprints (`hexagon:2612.01981v2/v3`, `hexagon:2612.02085v1/v2`, and `hexagon:2612.03278v1` in Lean 4.19.0 with 11,102 `native_decide` certificates and Kahn-Saks 1984 log-concavity as sole external mathematical hypothesis) present a computer-assisted proof of `delta(P) >= 1/3` and `delta(P) > 1/3 + 11/30000` for non-pagodas, explicitly noting in Section 1.4 that a human-comprehensible, certificate-free proof remains open.

Within the elementary, certificate-free Brightwell-Felsner-Trotter and height-displacement framework of `arXiv:2609.30888v2`, this result upgrades Theorem 1.3 for every integer `D >= 2` and every finite nonchain poset P with range `pi(P) <= D` to:

  `delta(P) > C_BFT + eta_D'`,

where `M_D = 2^(2D - 2) + binom(2D - 2, D - 1) - 1` and `eta_D' = 1 / (33 (D + 1) M_D) > 1 / (66 (D + 1) 4^(D - 1))`. This replaces the super-exponential bound `(D + 1)^(-3(D + 1)) / 12` with pure exponential decay `Omega(D^(-1) 4^(-D))` (for example, at `D = 2` from `4.234e-6` to `2.020e-3`, and at `D = 7` from `1.765e-23` to `7.547e-7`). It is presented strictly as an elementary, certificate-free exponential tightening of Theorem 1.3 of `arXiv:2609.30888v2`, not as an improvement over the computer-assisted general bound of `hexagon:2612.03278v1`.

A human-comprehensible, certificate-free proof of the full 1/3-2/3 conjecture remains open.
