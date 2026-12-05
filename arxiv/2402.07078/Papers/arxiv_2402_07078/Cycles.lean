module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiranmoy Pal, Sarojini Mohapatra, "Quantum
   pair state transfer on isomorphic branches", arXiv:2402.07078,
   https://arxiv.org/abs/2402.07078, DOI: https://doi.org/10.1016/j.laa.2026.03.026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2402_07078.Basic
public import Papers.arxiv_2402_07078.IsomorphicBranches

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.SpectralGraph.CyclePGST
import PaperLib.Combinatorics.SpectralGraph.PathPGST
import PaperLib.Combinatorics.SpectralGraph.PathSpectrum
import PaperLib.NumberTheory.Cyclotomic.CosineAlgebraic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Papers.arxiv_2402_07078.Periodicity
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Pair State Transfer on Cycles

This module formalizes Section 4.2 (`\subsection{Cycles}`) of Hiranmoy Pal and Sarojini
Mohapatra, *Quantum pair state transfer on isomorphic branches* (`arXiv:2402.07078`), proved under
standard Lean axioms:

- **PPST on cycles**: explicit witnesses for `C_4`, `C_6`, and `C_8`, and the complete
  classification `hasPerfectPairStateTransfer_cycleGraph_iff` (`n ∈ {4, 6, 8}`).
- **Edge-augmented cycles**: `cycleTenPlusTwoEdges`, `cycleTenPlusFourEdges`,
  and the `≤ 4` added-edges theorem
  `exists_supergraph_cycleGraph_hasPerfectPairStateTransfer_le_four_edges`.
- **Pair-PGST obstructions & constructions**: antipodal nonexistence, dyadic-cycle
  characterization, `P_{n/2 - 1}`-branch construction, and the
  complete cycle pair-PGST classification, completing Case 2 via Fourier
  eigenvector projection and cosine-shift cancellation.
- **Composite cycle families**: pair-PGST on `P_3 □ C_n`, `C_4 □ C_n`, `G.join C_n`, and
  `G.corona C_n`.

## Source correspondence

Corresponds to `QPST_on_isomrphic_branches.tex`, Section 4.2
(lines 507–601):
- Lines 508–510: `hasPerfectPairStateTransferAt_cycleGraph_four`,
  `hasPerfectPairStateTransferAt_cycleGraph_six`,
  `hasPerfectPairStateTransferAt_cycleGraph_eight`, `hasPerfectPairStateTransfer_cycleGraph_iff`.
- `\label{2fig3}` & lines 561–563: `cycleTenPlusTwoEdges`, `cycleTenPlusFourEdges`,
  `hasPerfectPairStateTransferAt_cycleTenPlusTwoEdges`,
  `hasPerfectPairStateTransferAt_cycleTenPlusFourEdges`,
  `exists_supergraph_cycleGraph_hasPerfectPairStateTransfer_le_four_edges`,
  `exists_supergraph_cycleGraph_of_pathThree_le_four_edges`,
  `exists_supergraph_cycleGraph_hasPerfectPairStateTransfer_of_gt_six`.
- `\label{2l3}` (Lemma 6, lines 566–568):
  `not_hasPrettyGoodPairStateTransfer_cycleGraph_antipodal`.
- `\label{2c4}` (Theorem 4, lines 570–572):
  `hasPrettyGoodPairStateTransfer_cycleGraph_two_pow_iff`.
- `\label{2c9}` (Theorem 5, lines 575–581): `hasPrettyGoodPairStateTransfer_cycleGraph_of_dyadic`.
- `\label{ct1}` (Theorem 6, lines 593–598): `hasPrettyGoodPairStateTransfer_cycleGraph_iff`.
- Line 600: `hasPrettyGoodPairStateTransfer_pathGraph_three_boxProd_cycleGraph`,
  `hasPrettyGoodPairStateTransfer_cycleGraph_four_boxProd_cycleGraph`,
  `hasPrettyGoodPairStateTransfer_join_cycleGraph`,
  `hasPrettyGoodPairStateTransfer_corona_cycleGraph`.

## Formalization notes

- Case 2 of Theorem `ct1` (`QPST_on_isomrphic_branches.tex:598`) invokes Lemma `al1` to claim
  pair-PGST for `(a, f(b))` when `f(a) = b`, whereas `al1` yields `(f(a), f(b)) = (b, f(b))`;
  `ct1_case2_rotation_counterexample` gives a counterexample on `C_4`, and
  `hasPrettyGoodPairStateTransfer_cycleGraph_iff` proves `ct1` via Fourier projection.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2402_07078

open SimpleGraph

/-! ### 1. Cycle Automorphisms, Isomorphic Path Branches, and Spectral Helpers -/

section CycleHelpers

private def cycleShiftAddIso {n : ℕ} [NeZero n] (s : Fin n) : cycleGraph n ≃g cycleGraph n where
  toEquiv := ⟨(· + s), (· - s), fun _ ↦ by simp, fun _ ↦ by simp⟩
  map_rel_iff' := by intro x y; simp [cycleGraph_adj']
private lemma cycleShiftAddIso_apply {n : ℕ} [NeZero n] (s x : Fin n) :
    cycleShiftAddIso s x = x + s := rfl
private def cycleReflIso {n : ℕ} [NeZero n] (u : Fin n) : cycleGraph n ≃g cycleGraph n where
  toEquiv := ⟨fun x ↦ u + u - x, fun x ↦ u + u - x,
    fun x ↦ sub_sub_cancel (u + u) x, fun x ↦ sub_sub_cancel (u + u) x⟩
  map_rel_iff' := by
    intro x y; simp only [Equiv.coe_fn_mk, cycleGraph_adj']
    rw [show u + u - x - (u + u - y) = y - x by abel,
      show u + u - y - (u + u - x) = x - y by abel, or_comm]
private lemma cycleReflIso_apply {n : ℕ} [NeZero n] (u x : Fin n) :
    cycleReflIso u x = u + u - x := rfl
private lemma cycleReflIso_fix_two_mul {n : ℕ} [NeZero n] {a x : Fin n}
    (hfix : cycleReflIso a x = x) : (x - a) + (x - a) = 0 := by
  rw [cycleReflIso_apply] at hfix
  calc (x - a) + (x - a) = x - (a + a - x) := by abel
    _ = 0 := by rw [hfix, sub_self]
private lemma cycleReflIso_fix_odd {n : ℕ} [NeZero n] (hodd : Odd n) (a x : Fin n)
    (hfix : cycleReflIso a x = x) : x = a := by
  have hdvd : n ∣ 2 * (x - a).1 := Nat.dvd_of_mod_eq_zero
    (by simpa [Fin.val_add, two_mul] using congrArg Fin.val (cycleReflIso_fix_two_mul hfix))
  exact sub_eq_zero.mp (Fin.ext (Nat.eq_zero_of_dvd_of_lt
    ((Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hdvd) (x - a).isLt))
private lemma cycleReflIso_fix_even {m : ℕ} [NeZero (2 * m)] (a x : Fin (2 * m)) :
    cycleReflIso a x = x ↔
      x = a ∨ x = ⟨(a.1 + m) % (2 * m), Nat.mod_lt _ (NeZero.pos _)⟩ := by
  have hm_lt : m < 2 * m := by have := NeZero.pos (2 * m); omega
  have h2m : (⟨m, hm_lt⟩ : Fin (2 * m)) + ⟨m, hm_lt⟩ = 0 := by
    ext; rw [Fin.val_add]; simp [← two_mul]
  constructor
  · intro hfix
    have hmod : ((x - a).1 + (x - a).1) % (2 * m) = 0 := by
      simpa [Fin.val_add] using congrArg Fin.val (cycleReflIso_fix_two_mul hfix)
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hq_le : q ≤ 1 := by have := (x - a).isLt; nlinarith
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · exact Or.inl (sub_eq_zero.mp (Fin.ext (by simp only [Fin.val_zero]; omega)))
    · right
      have hadd : x = ⟨m, hm_lt⟩ + a := eq_add_of_sub_eq (Fin.ext (by dsimp; omega))
      rw [hadd]; ext; simp [Fin.val_add, add_comm]
  · rintro (rfl | rfl)
    · rw [cycleReflIso_apply]; abel
    · rw [cycleReflIso_apply, show (⟨(a.1 + m) % (2 * m), Nat.mod_lt _ (NeZero.pos _)⟩ :
        Fin (2 * m)) = a + ⟨m, hm_lt⟩ by ext; simp [Fin.val_add]]
      calc a + a - (a + ⟨m, hm_lt⟩) = a - ⟨m, hm_lt⟩ + (⟨m, hm_lt⟩ + ⟨m, hm_lt⟩) := by
            rw [h2m, add_zero]; abel
        _ = a + ⟨m, hm_lt⟩ := by abel
private lemma not_hasPrettyGoodPairStateTransfer_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n)
    (hodd : Odd n) (a b c d : Fin n) :
    ¬ HasPrettyGoodPairStateTransfer (cycleGraph n) a b c d := by
  intro h
  have : NeZero n := ⟨by omega⟩
  obtain ⟨γ, t, hpgst⟩ := (hasPrettyGoodPairStateTransfer_def (cycleGraph n) a b c d).mp h
  have hlip := ((hasPrettyGoodPairStateTransferWith_def (cycleGraph n) a b c d γ t).mp hpgst).1
  rw [areLinearlyIndependentPairs_def] at hlip
  by_cases ha : a ≠ c ∧ a ≠ d
  · exact not_hasPrettyGoodPairStateTransfer_of_unique_fixed_point (cycleReflIso a)
      (by rw [cycleReflIso_apply]; abel) (fun x hx hfx ↦ hx (cycleReflIso_fix_odd hodd a x hfx))
      ha.1 ha.2 h
  · have hb : b ≠ c ∧ b ≠ d := by
      by_contra hbn; rw [not_and_or, not_ne_iff, not_ne_iff] at ha hbn
      rcases ha with hac | had <;> rcases hbn with hbc | hbd
      · exact hlip.1 (hac.trans hbc.symm)
      · exact hlip.2.2 (by rw [hac, hbd])
      · exact hlip.2.2 (by rw [had, hbc, Set.pair_comm])
      · exact hlip.1 (had.trans hbd.symm)
    exact not_hasPrettyGoodPairStateTransfer_of_unique_fixed_point (cycleReflIso b)
      (by rw [cycleReflIso_apply]; abel) (fun x hx hfx ↦ hx (cycleReflIso_fix_odd hodd b x hfx))
      hb.1 hb.2 h.swap_left
private lemma cycleGraph_adj_iff_nat {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨
      (u.1 = 0 ∧ v.1 = n - 1) ∨ (u.1 = n - 1 ∧ v.1 = 0) := by
  have : NeZero n := ⟨by omega⟩
  have hu := u.isLt; have hv := v.isLt
  have h1 : (1 : Fin n).1 = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  have step (x y : Fin n) (h : y = x + 1) : x.1 + 1 = y.1 ∨ (x.1 = n - 1 ∧ y.1 = 0) := by
    have hx := x.isLt; subst h; rw [Fin.val_add, h1]
    rcases lt_or_eq_of_le (by omega : x.1 + 1 ≤ n) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt]; left; rfl
    · rw [heq, Nat.mod_self]; right; omega
  have mk_adj (x y : Fin n) (h : x.1 + 1 = y.1 ∨ (x.1 = n - 1 ∧ y.1 = 0)) : y = x + 1 := by
    ext; rw [Fin.val_add, h1]; rcases h with h | ⟨h1', h2'⟩
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [h1', h2', show n - 1 + 1 = n by omega, Nat.mod_self]
  constructor
  · intro h; rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
    · rcases step u (u + 1) rfl with h | ⟨h1', h2'⟩ <;> tauto
    · rcases step v (v + 1) rfl with h | ⟨h1', h2'⟩ <;> tauto
  · rintro (h | h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩)
    · exact (mk_adj u v (Or.inl h)) ▸ TauCeti.cycleGraph_adj_add_one hn u
    · exact ((mk_adj v u (Or.inl h)) ▸ TauCeti.cycleGraph_adj_add_one hn v).symm
    · exact ((mk_adj v u (Or.inr ⟨h2', h1'⟩)) ▸ TauCeti.cycleGraph_adj_add_one hn v).symm
    · exact (mk_adj u v (Or.inr ⟨h1', h2'⟩)) ▸ TauCeti.cycleGraph_adj_add_one hn u

private def cycleBranchLeft (m : ℕ) (i : Fin (m - 1)) : Fin (2 * m) := ⟨i.1 + 1, by omega⟩

private def cycleBranchRight (m : ℕ) (i : Fin (m - 1)) : Fin (2 * m) :=
  ⟨2 * m - 1 - i.1, by omega⟩

private lemma isIsomorphicBranches_cycleBranch {m : ℕ} (hm : 2 ≤ m) :
    IsIsomorphicBranches (pathGraph (m - 1)) (cycleGraph (2 * m))
      (cycleBranchLeft m) (cycleBranchRight m) := by
  rw [isIsomorphicBranches_def]; have hn : 3 ≤ 2 * m := by omega
  refine ⟨fun x y h ↦ Fin.ext (by have := Fin.mk.inj h; omega),
    fun x y h ↦ Fin.ext (by have := Fin.mk.inj h; omega),
    fun x y h ↦ by have := Fin.mk.inj h; omega,
    fun x y ↦ by rw [cycleGraph_adj_iff_nat hn, pathGraph_adj]; simp [cycleBranchLeft],
    fun x y ↦ by rw [cycleGraph_adj_iff_nat hn, pathGraph_adj]; simp [cycleBranchRight]; omega,
    fun x y ↦ by rw [cycleGraph_adj_iff_nat hn]; simp [cycleBranchLeft, cycleBranchRight]; omega,
    fun x y hy₁ hy₂ ↦ ?_⟩
  have hy0m : y.1 = 0 ∨ y.1 = m := by
    by_contra hnot; have := y.isLt
    rcases (by omega : (1 ≤ y.1 ∧ y.1 ≤ m - 1) ∨ (m + 1 ≤ y.1 ∧ y.1 ≤ 2 * m - 1)) with
      ⟨_, _⟩ | ⟨_, _⟩
    · exact hy₁ ⟨y.1 - 1, by omega⟩ (Fin.ext (by simp [cycleBranchLeft]; omega))
    · exact hy₂ ⟨2 * m - 1 - y.1, by omega⟩ (Fin.ext (by simp [cycleBranchRight]; omega))
  rw [cycleGraph_adj_iff_nat hn, cycleGraph_adj_iff_nat hn]
  simp only [cycleBranchLeft, cycleBranchRight]; rcases hy0m with h | h <;> rw [h] <;> omega

private lemma isIsomorphicBranches_cycleBranch_of_eq {n m : ℕ} (hm : 2 ≤ m) (hn : n = 2 * m) :
    IsIsomorphicBranches (pathGraph (m - 1)) (cycleGraph n)
      (fun i : Fin (m - 1) ↦ ⟨i.1 + 1, by omega⟩)
      (fun i : Fin (m - 1) ↦ ⟨n - 1 - i.1, by omega⟩) := by
  subst hn; exact isIsomorphicBranches_cycleBranch hm

private lemma exists_hasPerfectStateTransfer_of_pair {V₁ V : Type*} [Fintype V₁] [Fintype V]
    [DecidableEq V₁] [DecidableEq V] {X₁ : SimpleGraph V₁} {G : SimpleGraph V}
    [DecidableRel X₁.Adj] [DecidableRel G.Adj] {ι₁ ι₂ : V₁ → V}
    (h : IsIsomorphicBranches X₁ G ι₁ ι₂) {a : V₁} {c d : V}
    (hppst : HasPerfectPairStateTransfer G (ι₁ a) (ι₂ a) c d) :
    ∃ b : V₁, X₁.HasPerfectStateTransfer a b := by
  obtain ⟨b, hcases, _, hpgst⟩ :=
    h.exists_hasPrettyGoodStateTransfer_of_pair hppst.hasPrettyGoodPairStateTransfer
  obtain ⟨γ', t', hpgst'⟩ := (X₁.hasPrettyGoodStateTransfer_def a b).mp hpgst
  have hab : a ≠ b := ((X₁.hasPGSTWith_def a b γ' t').mp hpgst').1
  obtain ⟨τ, hτ_pos, hτ⟩ := (hasPerfectPairStateTransfer_iff_exists_pos G _ _ _ _).mp hppst
  obtain ⟨_, γ₀, hmul⟩ := (hasPerfectPairStateTransferAt_def G _ _ _ _ _).mp hτ
  obtain ⟨γ, hmul_b⟩ : ∃ γ : ℂ, G.quantumWalk τ *ᵥ pairDiffVec (ι₁ a) (ι₂ a) =
      γ • pairDiffVec (ι₁ b) (ι₂ b) := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨γ₀, hmul⟩
    · exact ⟨-γ₀, by rw [hmul, pairDiffVec_swap (ι₁ b) (ι₂ b), smul_neg, neg_smul]⟩
  let B : Matrix V V₁ ℂ := (branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom
  have hBB : Bᵀ * B = 1 := by
    have hreal := congrArg (Matrix.map · Complex.ofRealHom)
      (transpose_branchAntiMatrix_mul_self (V := V) h.inj₁ h.inj₂ h.disj)
    rw [Matrix.map_mul, Matrix.transpose_map] at hreal
    ext i j; simpa [B, Matrix.one_apply] using congrFun (congrFun hreal i) j
  have hinv_sqrt : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
    have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast; field_simp [hsqrt]
  have hL_lhs : ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      (Bᵀ *ᵥ (G.quantumWalk τ *ᵥ pairDiffVec (ι₁ a) (ι₂ a))) =
      X₁.quantumWalk τ *ᵥ Pi.single a 1 := by
    rw [h.quantumWalk_mulVec_pairDiffVec τ a, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBB,
      Matrix.one_mulVec, smul_smul, hinv_sqrt, one_smul]
  have hL_rhs : ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      (Bᵀ *ᵥ (γ • (pairDiffVec (ι₁ b) (ι₂ b) : V → ℂ))) = γ • Pi.single b 1 := by
    rw [pairDiffVec_eq_sqrt_two_smul_branchAntiMatrix_mulVec h.disj, smul_comm γ,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec,
      smul_smul, hinv_sqrt, one_smul]
  exact ⟨b, (X₁.hasPerfectStateTransfer_def a b).mpr ⟨τ,
    (X₁.hasPerfectStateTransferAt_iff_exists_mulVec a b τ).mpr
      ⟨hab, hτ_pos, γ, by rw [← hL_lhs, hmul_b, hL_rhs]⟩⟩⟩

private lemma int_dvd_sub_eq_of_lt {n : ℕ} {a b : Fin n}
    (h : (n : ℤ) ∣ (a.1 : ℤ) - (b.1 : ℤ)) : a = b := by
  obtain ⟨q, hq⟩ := h
  have hq0 : q = 0 := by
    have : (a.1 : ℤ) < n := Int.ofNat_lt.mpr a.isLt
    have : (b.1 : ℤ) < n := Int.ofNat_lt.mpr b.isLt; nlinarith
  rw [hq0, mul_zero] at hq; exact Fin.ext (by omega)

private lemma dotProduct_pairDiffVec {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]
    (v : V → R) (a b : V) : v ⬝ᵥ (pairDiffVec a b : V → R) = v a - v b := by
  simp [dotProduct, pairDiffVec_apply, mul_sub, Finset.sum_sub_distrib]

private lemma exp_pow_eq_exp_pow_iff {n : ℕ} (hn : 0 < n) (r a b : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) ^ (r * a) =
      Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) ^ (r * b) ↔
      (n : ℤ) ∣ (r : ℤ) * ((a : ℤ) - (b : ℤ)) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hdiv : Complex.exp ((r * a : ℕ) * (2 * Real.pi * Complex.I / (n : ℂ))) =
        Complex.exp ((r * b : ℕ) * (2 * Real.pi * Complex.I / (n : ℂ))) ↔
        Complex.exp ((((r : ℤ) * ((a : ℤ) - (b : ℤ)) : ℤ) : ℂ) *
          (2 * Real.pi * Complex.I / (n : ℂ))) = 1 := by
    rw [show (((r : ℤ) * ((a : ℤ) - (b : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) =
        (r * a : ℕ) * (2 * Real.pi * Complex.I / (n : ℂ)) -
          (r * b : ℕ) * (2 * Real.pi * Complex.I / (n : ℂ)) by push_cast; ring,
      Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
  rw [hdiv, Complex.exp_eq_one_iff]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨q, by rw [hq]; push_cast; field_simp [hn0]⟩⟩
  have hmul := congrArg (· * (n : ℂ)) hq
  have hC : (((r : ℤ) * ((a : ℤ) - (b : ℤ)) : ℤ) : ℂ) = ((q * (n : ℤ) : ℤ) : ℂ) := by
    apply mul_right_cancel₀ hpi
    calc (((r : ℤ) * ((a : ℤ) - (b : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
        = ((((r : ℤ) * ((a : ℤ) - (b : ℤ)) : ℤ) : ℂ) *
            (2 * Real.pi * Complex.I / (n : ℂ))) * (n : ℂ) := by field_simp [hn0]
      _ = ((q * (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hmul]; push_cast; ring
  have := Int.cast_injective hC; linarith

private lemma cycleFourier_ofReal_eq_exp_pow (n r : ℕ) (x : Fin n) :
    ((cycleCosVec n r x : ℝ) : ℂ) + Complex.I * ((cycleSinVec n r x : ℝ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) ^ (r * x.1) := by
  rw [← Complex.exp_nat_mul]
  have harg : ((r * x.1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) =
      ((2 * Real.pi * (r : ℝ) * (x.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I]
  simp [cycleCosVec_apply, cycleSinVec_apply, Complex.ofReal_cos, Complex.ofReal_sin]; ring

private lemma dotProduct_spectralProj_pairDiffVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} {v : V → ℝ}
    (hv : G.spectralProj θ *ᵥ v = v) (x y : V) :
    v x - v y = (G.spectralProj θ *ᵥ pairDiffVec x y) ⬝ᵥ v :=
  calc v x - v y = pairDiffVec x y ⬝ᵥ v := by rw [← dotProduct_pairDiffVec, dotProduct_comm]
    _ = pairDiffVec x y ⬝ᵥ (G.spectralProj θ *ᵥ v) := by rw [hv]
    _ = (pairDiffVec x y ᵥ* G.spectralProj θ) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = (pairDiffVec x y ᵥ* (G.spectralProj θ)ᵀ) ⬝ᵥ v := by rw [G.spectralProj_transpose θ]
    _ = (G.spectralProj θ *ᵥ pairDiffVec x y) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]

private lemma two_mul_cos_two_pi_div_mem_pairEigenvalueSupport {n : ℕ} (hn : 3 ≤ n)
    {a b : Fin n} (hab : a ≠ b) :
    2 * Real.cos (2 * Real.pi / (n : ℝ)) ∈ pairEigenvalueSupport (cycleGraph n) a b := by
  rw [mem_pairEigenvalueSupport_iff]; intro h0
  set θ : ℝ := 2 * Real.cos (2 * Real.pi / (n : ℝ))
  have hθ : θ = 2 * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ)) := by simp [θ]
  have hdot (v : Fin n → ℝ) (hv : (cycleGraph n).spectralProj θ *ᵥ v = v) : v a = v b :=
    sub_eq_zero.mp (by rw [dotProduct_spectralProj_pairDiffVec (cycleGraph n) hv, h0,
      zero_dotProduct])
  have hc := hdot _
    ((cycleGraph n).spectralProj_mulVec_eq_self (hθ ▸ adjMatrix_mulVec_cycleCosVec hn 1))
  have hs := hdot _
    ((cycleGraph n).spectralProj_mulVec_eq_self (hθ ▸ adjMatrix_mulVec_cycleSinVec hn 1))
  have hdvd := (exp_pow_eq_exp_pow_iff (n := n) (by omega) 1 a.1 b.1).mp <| by
    rw [← cycleFourier_ofReal_eq_exp_pow, ← cycleFourier_ofReal_eq_exp_pow, hc, hs]
  exact hab (int_dvd_sub_eq_of_lt (by simpa using hdvd))

end CycleHelpers

/-! ### 2. Perfect Pair State Transfer on `C_4`, `C_6`, `C_8`, and Edge-Augmented `C_n` -/

section CyclePPSTAndAugmented

/-- **PPST on `C_4`**: `(cycleGraph 4)` exhibits PPST between `(0, 1)` and `(2, 3)` at
`Real.pi / 2`. -/
theorem hasPerfectPairStateTransferAt_cycleGraph_four :
    HasPerfectPairStateTransferAt (cycleGraph 4) 0 1 2 3 (Real.pi / 2) := by
  rw [hasPerfectPairStateTransferAt_def, areLinearlyIndependentPairs_def]
  refine ⟨⟨by decide, by decide, fun heq ↦ by
    simpa using (Set.ext_iff.mp heq 0).mp (Set.mem_insert 0 _)⟩, ?_⟩
  obtain ⟨_, _, γ, hγ, hmul0⟩ :=
    ((cycleGraph 4).hasPerfectStateTransferAt_def 0 2 (Real.pi / 2)).mp
      hasPerfectStateTransferAt_cycleGraph_four_zero_two
  have h02 : (cycleGraph 4).quantumWalk (Real.pi / 2) 0 2 = γ :=
    ((cycleGraph 4).quantumWalk_mulVec_single_eq_smul_iff (Real.pi / 2) 0 2 γ).mp hmul0 |>.1
  have h13 : (cycleGraph 4).quantumWalk (Real.pi / 2) 1 3 = γ := by
    have hiso := (cycleShiftAddIso (1 : Fin 4)).quantumWalk_apply (Real.pi / 2) 0 2
    rw [cycleShiftAddIso_apply, cycleShiftAddIso_apply] at hiso; simpa [h02] using hiso
  have hmul1 : (cycleGraph 4).quantumWalk (Real.pi / 2) *ᵥ Pi.single 1 1 = γ • Pi.single 3 1 :=
    ((cycleGraph 4).quantumWalk_mulVec_single_eq_smul_iff (Real.pi / 2) 1 3 γ).mpr ⟨h13, hγ⟩
  exact ⟨γ, by rw [pairDiffVec_def, pairDiffVec_def, Matrix.mulVec_sub, hmul0, hmul1, smul_sub]⟩

/-- **PPST on `C_6`**: `(cycleGraph 6)` exhibits PPST between `(1, 5)` and `(2, 4)` at
`Real.pi / 2`. -/
theorem hasPerfectPairStateTransferAt_cycleGraph_six :
    HasPerfectPairStateTransferAt (cycleGraph 6) 1 5 2 4 (Real.pi / 2) :=
  (isIsomorphicBranches_cycleBranch (m := 3) (by omega)).hasPerfectPairStateTransferAt
    hasPerfectStateTransferAt_pathGraph_two

/-- **PPST on `C_8`**: `(cycleGraph 8)` exhibits PPST between `(1, 7)` and `(3, 5)` at
`Real.pi / Real.sqrt 2`. -/
theorem hasPerfectPairStateTransferAt_cycleGraph_eight :
    HasPerfectPairStateTransferAt (cycleGraph 8) 1 7 3 5 (Real.pi / Real.sqrt 2) :=
  (isIsomorphicBranches_cycleBranch (m := 4) (by omega)).hasPerfectPairStateTransferAt
    hasPerfectStateTransferAt_pathGraph_three

private lemma hasPerfectPairStateTransferAt_fin10_of_branches {G : SimpleGraph (Fin 10)}
    [DecidableRel G.Adj] (a b c d : Fin 10)
    (h : (∀ x y : Fin 2, ![a, c] x = ![a, c] y → x = y) ∧
      (∀ x y : Fin 2, ![b, d] x = ![b, d] y → x = y) ∧
      (∀ x y : Fin 2, ![a, c] x ≠ ![b, d] y) ∧
      (∀ x y : Fin 2, G.Adj (![a, c] x) (![a, c] y) ↔ (pathGraph 2).Adj x y) ∧
      (∀ x y : Fin 2, G.Adj (![b, d] x) (![b, d] y) ↔ (pathGraph 2).Adj x y) ∧
      (∀ x y : Fin 2, ¬ G.Adj (![a, c] x) (![b, d] y)) ∧
      (∀ (x : Fin 2) (y : Fin 10),
        (∀ z : Fin 2, y ≠ ![a, c] z) → (∀ z : Fin 2, y ≠ ![b, d] z) →
          (G.Adj (![a, c] x) y ↔ G.Adj (![b, d] x) y))) :
    HasPerfectPairStateTransferAt G a b c d (Real.pi / 2) := by
  have hbr : IsIsomorphicBranches (pathGraph 2) G ![a, c] ![b, d] := by
    rw [isIsomorphicBranches_def]
    exact ⟨fun _ _ ↦ h.1 _ _, fun _ _ ↦ h.2.1 _ _, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  simpa using hbr.hasPerfectPairStateTransferAt hasPerfectStateTransferAt_pathGraph_two

/-- Left graph of `\label{2fig3}`: `cycleGraph 10` augmented with the two edges `{2, 7}` and
`{3, 8}` (1-indexed `{3, 8}` and `{4, 9}`). -/
def cycleTenPlusTwoEdges : SimpleGraph (Fin 10) where
  Adj u v := (cycleGraph 10).Adj u v ∨
    (u = 2 ∧ v = 7) ∨ (u = 7 ∧ v = 2) ∨ (u = 3 ∧ v = 8) ∨ (u = 8 ∧ v = 3)
  symm := ⟨by rintro u v (h | h); exacts [Or.inl h.symm, Or.inr (by tauto)]⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact (cycleGraph 10).loopless.irrefl u h
    all_goals exact absurd h (by decide)⟩

theorem cycleTenPlusTwoEdges_def :
    cycleTenPlusTwoEdges.Adj = fun u v : Fin 10 ↦ (cycleGraph 10).Adj u v ∨
      (u = 2 ∧ v = 7) ∨ (u = 7 ∧ v = 2) ∨ (u = 3 ∧ v = 8) ∨ (u = 8 ∧ v = 3) := by rfl

@[simp, grind =]
theorem cycleTenPlusTwoEdges_adj (u v : Fin 10) :
    cycleTenPlusTwoEdges.Adj u v ↔ (cycleGraph 10).Adj u v ∨
      (u = 2 ∧ v = 7) ∨ (u = 7 ∧ v = 2) ∨ (u = 3 ∧ v = 8) ∨ (u = 8 ∧ v = 3) := by rfl

instance instDecidableRelCycleTenPlusTwoEdgesAdj : DecidableRel cycleTenPlusTwoEdges.Adj :=
  fun u v ↦ decidable_of_iff' _ (cycleTenPlusTwoEdges_adj u v)

/-- **PPST on `C_{10}` with two added edges (`\label{2fig3}` left)**: `(4, 6)` transfers to
`(3, 7)` (1-indexed `(a, b) = (5, 7)` to `(c, d) = (4, 8)`) at time `Real.pi / 2`. -/
theorem hasPerfectPairStateTransferAt_cycleTenPlusTwoEdges :
    HasPerfectPairStateTransferAt cycleTenPlusTwoEdges 4 6 3 7 (Real.pi / 2) :=
  hasPerfectPairStateTransferAt_fin10_of_branches 4 6 3 7 (by decide)

/-- Right graph of `\label{2fig3}`: `cycleGraph 10` augmented with the four edges `{2, 8}`,
`{3, 9}`, `{4, 6}`, and `{5, 7}` (1-indexed `{3, 9}`, `{4, 10}`, `{5, 7}`, `{6, 8}`). -/
def cycleTenPlusFourEdges : SimpleGraph (Fin 10) where
  Adj u v := (cycleGraph 10).Adj u v ∨
    (u = 2 ∧ v = 8) ∨ (u = 8 ∧ v = 2) ∨ (u = 3 ∧ v = 9) ∨ (u = 9 ∧ v = 3) ∨
    (u = 4 ∧ v = 6) ∨ (u = 6 ∧ v = 4) ∨ (u = 5 ∧ v = 7) ∨ (u = 7 ∧ v = 5)
  symm := ⟨by rintro u v (h | h); exacts [Or.inl h.symm, Or.inr (by tauto)]⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact (cycleGraph 10).loopless.irrefl u h
    all_goals exact absurd h (by decide)⟩

theorem cycleTenPlusFourEdges_def :
    cycleTenPlusFourEdges.Adj = fun u v : Fin 10 ↦ (cycleGraph 10).Adj u v ∨
      (u = 2 ∧ v = 8) ∨ (u = 8 ∧ v = 2) ∨ (u = 3 ∧ v = 9) ∨ (u = 9 ∧ v = 3) ∨
      (u = 4 ∧ v = 6) ∨ (u = 6 ∧ v = 4) ∨ (u = 5 ∧ v = 7) ∨ (u = 7 ∧ v = 5) := by rfl

@[simp, grind =]
theorem cycleTenPlusFourEdges_adj (u v : Fin 10) :
    cycleTenPlusFourEdges.Adj u v ↔ (cycleGraph 10).Adj u v ∨
      (u = 2 ∧ v = 8) ∨ (u = 8 ∧ v = 2) ∨ (u = 3 ∧ v = 9) ∨ (u = 9 ∧ v = 3) ∨
      (u = 4 ∧ v = 6) ∨ (u = 6 ∧ v = 4) ∨ (u = 5 ∧ v = 7) ∨ (u = 7 ∧ v = 5) := by rfl

instance instDecidableRelCycleTenPlusFourEdgesAdj : DecidableRel cycleTenPlusFourEdges.Adj :=
  fun u v ↦ decidable_of_iff' _ (cycleTenPlusFourEdges_adj u v)

/-- **PPST on `C_{10}` with four added edges (`\label{2fig3}` right)**: `(4, 7)` transfers to
`(3, 8)` (1-indexed `(a, b) = (5, 8)` to `(c, d) = (4, 9)`) at time `Real.pi / 2`. -/
theorem hasPerfectPairStateTransferAt_cycleTenPlusFourEdges :
    HasPerfectPairStateTransferAt cycleTenPlusFourEdges 4 7 3 8 (Real.pi / 2) :=
  hasPerfectPairStateTransferAt_fin10_of_branches 4 7 3 8 (by decide)

/-- **Adding at most `4` edges to `C_n` (`n > 6`) for PPST**: if `cycleGraph n` contains two
vertex-disjoint induced copies of `pathGraph 2` with no edges between them, then adding at most
`4` edges yields a supergraph `G ≥ cycleGraph n` admitting PPST at time `Real.pi / 2`. -/
theorem exists_supergraph_cycleGraph_hasPerfectPairStateTransfer_le_four_edges
    {n : ℕ} (hn : 6 < n) {ι₁ ι₂ : Fin 2 → Fin n}
    (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂)
    (hdisj : ∀ x y : Fin 2, ι₁ x ≠ ι₂ y)
    (hind₁ : ∀ x y : Fin 2, (cycleGraph n).Adj (ι₁ x) (ι₁ y) ↔ (pathGraph 2).Adj x y)
    (hind₂ : ∀ x y : Fin 2, (cycleGraph n).Adj (ι₂ x) (ι₂ y) ↔ (pathGraph 2).Adj x y)
    (hno : ∀ x y : Fin 2, ¬ (cycleGraph n).Adj (ι₁ x) (ι₂ y)) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      cycleGraph n ≤ G ∧
      (G.edgeFinset \ (cycleGraph n).edgeFinset).card ≤ 4 ∧
      ∃ a b c d : Fin n, HasPerfectPairStateTransferAt G a b c d (Real.pi / 2) := by
  classical
  let Out : Fin n → Prop := fun v ↦ (∀ z : Fin 2, v ≠ ι₁ z) ∧ (∀ z : Fin 2, v ≠ ι₂ z)
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ (cycleGraph n).Adj u v ∨
        (∃ x : Fin 2, Out v ∧ ((u = ι₁ x ∧ (cycleGraph n).Adj (ι₂ x) v) ∨
          (u = ι₂ x ∧ (cycleGraph n).Adj (ι₁ x) v))) ∨
        (∃ x : Fin 2, Out u ∧ ((v = ι₁ x ∧ (cycleGraph n).Adj (ι₂ x) u) ∨
          (v = ι₂ x ∧ (cycleGraph n).Adj (ι₁ x) u)))
      symm := ⟨by
        rintro _ _ (h | h | h)
        exacts [Or.inl h.symm, Or.inr (Or.inr h), Or.inr (Or.inl h)]⟩
      loopless := ⟨by
        rintro _ (h | ⟨x, h, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨x, h, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩)
        exacts [(cycleGraph n).loopless.irrefl _ h, h.1 x rfl, h.2 x rfl, h.1 x rfl, h.2 x rfl]⟩ }
  have hbr : IsIsomorphicBranches (pathGraph 2) G ι₁ ι₂ := by
    rw [isIsomorphicBranches_def]
    refine ⟨h₁, h₂, hdisj, fun x y ↦ ?_, fun x y ↦ ?_, fun x y h ↦ ?_, fun x y hy₁ hy₂ ↦ ?_⟩
    · rw [← hind₁ x y]; refine ⟨fun h ↦ ?_, Or.inl⟩
      rcases h with h | ⟨_, hy, _⟩ | ⟨_, hx, _⟩
      exacts [h, absurd rfl (hy.1 y), absurd rfl (hx.1 x)]
    · rw [← hind₂ x y]; refine ⟨fun h ↦ ?_, Or.inl⟩
      rcases h with h | ⟨_, hy, _⟩ | ⟨_, hx, _⟩
      exacts [h, absurd rfl (hy.2 y), absurd rfl (hx.2 x)]
    · rcases h with h | ⟨_, hy, _⟩ | ⟨_, hx, _⟩; exacts [hno x y h, hy.2 y rfl, hx.1 x rfl]
    · have hy_out : Out y := ⟨hy₁, hy₂⟩
      have hG1 : G.Adj (ι₁ x) y ↔ (cycleGraph n).Adj (ι₁ x) y ∨ (cycleGraph n).Adj (ι₂ x) y := by
        refine ⟨?_, fun h ↦ h.elim Or.inl fun h2 ↦ Or.inr (Or.inl ⟨x, hy_out, Or.inl ⟨rfl, h2⟩⟩)⟩
        rintro (h | ⟨z, _, ⟨heq, hadj⟩ | ⟨heq, _⟩⟩ | ⟨_, hn', _⟩)
        exacts [Or.inl h, Or.inr (h₁ heq ▸ hadj), absurd heq (hdisj x z), absurd rfl (hn'.1 x)]
      have hG2 : G.Adj (ι₂ x) y ↔ (cycleGraph n).Adj (ι₂ x) y ∨ (cycleGraph n).Adj (ι₁ x) y := by
        refine ⟨?_, fun h ↦ h.elim Or.inl fun h1 ↦ Or.inr (Or.inl ⟨x, hy_out, Or.inr ⟨rfl, h1⟩⟩)⟩
        rintro (h | ⟨z, _, ⟨heq, _⟩ | ⟨heq, hadj⟩⟩ | ⟨_, hn', _⟩)
        exacts [Or.inl h, absurd heq.symm (hdisj z x), Or.inr (h₂ heq ▸ hadj),
          absurd rfl (hn'.2 x)]
      rw [hG1, hG2, or_comm]
  let sideSet : Bool × Fin 2 → Finset (Sym2 (Fin n)) := fun (side, x) ↦
    (((cycleGraph n).neighborFinset (if side then ι₂ x else ι₁ x)).filter Out).image
      fun v ↦ s(if side then ι₁ x else ι₂ x, v)
  have hsub_edges : G.edgeFinset \ (cycleGraph n).edgeFinset ⊆
      (Finset.univ : Finset (Bool × Fin 2)).biUnion sideSet := by
    rintro ⟨u, v⟩ hs; rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset,
      mem_edgeSet, mem_edgeSet] at hs; rw [Finset.mem_biUnion]
    have mem_ss (side : Bool) (x : Fin 2) {w : Fin n} (hw : Out w)
        (hadj : (cycleGraph n).Adj (if side then ι₂ x else ι₁ x) w) :
        s(if side then ι₁ x else ι₂ x, w) ∈ sideSet (side, x) :=
      Finset.mem_image.mpr
        ⟨w, Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj, hw⟩, rfl⟩
    rcases hs.1 with h | ⟨x, hv, ⟨rfl, hadj⟩ | ⟨rfl, hadj⟩⟩ | ⟨x, hu, ⟨rfl, hadj⟩ | ⟨rfl, hadj⟩⟩
    · exact absurd h hs.2
    · exact ⟨(true, x), Finset.mem_univ _, mem_ss true x hv hadj⟩
    · exact ⟨(false, x), Finset.mem_univ _, mem_ss false x hv hadj⟩
    · refine ⟨(true, x), Finset.mem_univ _, ?_⟩
      change s(u, ι₁ x) ∈ _; rw [Sym2.eq_swap]; exact mem_ss true x hu hadj
    · refine ⟨(false, x), Finset.mem_univ _, ?_⟩
      change s(u, ι₂ x) ∈ _; rw [Sym2.eq_swap]; exact mem_ss false x hu hadj
  have hside_le1 : ∀ p : Bool × Fin 2, (sideSet p).card ≤ 1 := by
    rintro ⟨side, x⟩; refine Finset.card_image_le.trans ?_
    let u' : Fin n := if side then ι₂ x else ι₁ x
    let part : Fin n := if side then ι₂ (1 - x) else ι₁ (1 - x)
    have hadj_part : (cycleGraph n).Adj u' part := by
      have hx2 : (pathGraph 2).Adj x (1 - x) := by fin_cases x <;> decide
      cases side <;> [simpa [u', part] using (hind₁ x (1 - x)).mpr hx2;
        simpa [u', part] using (hind₂ x (1 - x)).mpr hx2]
    have hnot_out : ¬ Out part := fun hout ↦ by
      cases side <;> [exact hout.1 (1 - x) rfl; exact hout.2 (1 - x) rfl]
    have hfilt_sub : ((cycleGraph n).neighborFinset u').filter Out ⊆
        ((cycleGraph n).neighborFinset u').erase part := fun v hv ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hnot_out (heq ▸ (Finset.mem_filter.mp hv).2),
        (Finset.mem_filter.mp hv).1⟩
    have hcard_er := Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hadj_part)
    have hdeg2 : ((cycleGraph n).neighborFinset u').card = 2 := by
      rw [card_neighborFinset_eq_degree]
      exact (isRegularOfDegree_cycleGraph (by omega : 3 ≤ n)).degree_eq u'
    exact (Finset.card_le_card hfilt_sub).trans (by omega)
  have hcard : (G.edgeFinset \ (cycleGraph n).edgeFinset).card ≤ 4 :=
    (Finset.card_le_card hsub_edges).trans <| Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun p _ ↦ hside_le1 p).trans (by decide)
  exact ⟨G, inferInstance, fun _ _ h ↦ Or.inl h, hcard, ι₁ 0, ι₂ 0, ι₁ 1, ι₂ 1,
    hbr.hasPerfectPairStateTransferAt hasPerfectStateTransferAt_pathGraph_two⟩

/-- Specialization of the `≤ 4`-edge theorem to two vertex-disjoint induced copies of
`pathGraph 3` inside `cycleGraph n` (`6 < n`). -/
theorem exists_supergraph_cycleGraph_of_pathThree_le_four_edges
    {n : ℕ} (hn : 6 < n) {ι₁ ι₂ : Fin 3 → Fin n}
    (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂)
    (hdisj : ∀ x y : Fin 3, ι₁ x ≠ ι₂ y)
    (hind₁ : ∀ x y : Fin 3, (cycleGraph n).Adj (ι₁ x) (ι₁ y) ↔ (pathGraph 3).Adj x y)
    (hind₂ : ∀ x y : Fin 3, (cycleGraph n).Adj (ι₂ x) (ι₂ y) ↔ (pathGraph 3).Adj x y)
    (hno : ∀ x y : Fin 3, ¬ (cycleGraph n).Adj (ι₁ x) (ι₂ y)) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      cycleGraph n ≤ G ∧
      (G.edgeFinset \ (cycleGraph n).edgeFinset).card ≤ 4 ∧
      ∃ a b c d : Fin n, HasPerfectPairStateTransferAt G a b c d (Real.pi / 2) :=
  let j : Fin 2 → Fin 3 := Fin.castLE (by omega)
  have hj : Function.Injective j := Fin.castLE_injective (by omega)
  exists_supergraph_cycleGraph_hasPerfectPairStateTransfer_le_four_edges hn (h₁.comp hj)
    (h₂.comp hj) (fun x y ↦ hdisj (j x) (j y))
    (fun x y ↦ (hind₁ (j x) (j y)).trans (by simp [j, pathGraph_adj]))
    (fun x y ↦ (hind₂ (j x) (j y)).trans (by simp [j, pathGraph_adj]))
    (fun x y ↦ hno (j x) (j y))

/-- Unconditional `≤ 4`-edge PPST theorem on `cycleGraph n` for all `6 < n` (via `{0, 1}` and
`{3, 4}`). -/
theorem exists_supergraph_cycleGraph_hasPerfectPairStateTransfer_of_gt_six
    {n : ℕ} (hn : 6 < n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      cycleGraph n ≤ G ∧
      (G.edgeFinset \ (cycleGraph n).edgeFinset).card ≤ 4 ∧
      ∃ a b c d : Fin n, HasPerfectPairStateTransferAt G a b c d (Real.pi / 2) := by
  let ι₁ : Fin 2 → Fin n := fun i ↦ ⟨i.1, by omega⟩
  let ι₂ : Fin 2 → Fin n := fun i ↦ ⟨i.1 + 3, by omega⟩
  have hn3 : 3 ≤ n := by omega
  exact exists_supergraph_cycleGraph_hasPerfectPairStateTransfer_le_four_edges hn
    (ι₁ := ι₁) (ι₂ := ι₂)
    (fun x y h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [ι₁] at this; omega))
    (fun x y h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [ι₂] at this; omega))
    (fun x y h ↦ by have := congrArg Fin.val h; dsimp [ι₁, ι₂] at this; omega)
    (fun x y ↦ by simp only [ι₁, cycleGraph_adj_iff_nat hn3, pathGraph_adj]; omega)
    (fun x y ↦ by simp only [ι₂, cycleGraph_adj_iff_nat hn3, pathGraph_adj]; omega)
    (fun x y ↦ by simp only [ι₁, ι₂, cycleGraph_adj_iff_nat hn3]; omega)

end CyclePPSTAndAugmented

/-! ### 3. Antipodal Obstruction (`2l3`), Dyadic Cycles (`2c4`), and Branch PGST (`2c9`) -/

section CyclePGSTConstructions

/-- **Lemma `2l3`**: there is no pretty good pair state transfer from a pair of antipodal
vertices `(a, a + m)` in an even cycle `cycleGraph (2 * m)` (`2 ≤ m`). -/
theorem not_hasPrettyGoodPairStateTransfer_cycleGraph_antipodal {m : ℕ} (hm : 2 ≤ m)
    (a c d : Fin (2 * m)) :
    ¬ HasPrettyGoodPairStateTransfer (cycleGraph (2 * m)) a
      ⟨(a.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ c d := by
  intro h
  have : NeZero (2 * m) := ⟨by omega⟩
  let b : Fin (2 * m) := ⟨(a.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
  obtain ⟨hφc, hφd⟩ := (h.aut_fix_iff (cycleReflIso a)).mp
    ⟨(cycleReflIso_fix_even a a).mpr (Or.inl rfl), (cycleReflIso_fix_even a b).mpr (Or.inr rfl)⟩
  obtain ⟨γ, t, hpgst⟩ := (hasPrettyGoodPairStateTransfer_def (cycleGraph (2 * m)) a b c d).mp h
  have hlip := ((hasPrettyGoodPairStateTransferWith_def (cycleGraph (2 * m)) a b c d γ t).mp
    hpgst).1
  rw [areLinearlyIndependentPairs_def] at hlip
  have hc := (cycleReflIso_fix_even a c).mp hφc
  have hd := (cycleReflIso_fix_even a d).mp hφd
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  exacts [hlip.2.1 rfl, hlip.2.2 rfl, hlip.2.2 (Set.pair_comm _ _), hlip.2.1 rfl]

/-- **Theorem `2c4`**: in `cycleGraph (2 ^ k)` (`2 ≤ k`), pair-PGST occurs between `(a, b)`
(`a ≠ b`) and `(a + 2 ^ k / 2, b + 2 ^ k / 2)` if and only if `(a + 2 ^ k / 2) % 2 ^ k ≠ b`. -/
theorem hasPrettyGoodPairStateTransfer_cycleGraph_two_pow_iff {k : ℕ} (hk : 2 ≤ k)
    {a b : Fin (2 ^ k)} (hab : a ≠ b) :
    HasPrettyGoodPairStateTransfer (cycleGraph (2 ^ k)) a b
        ⟨(a.1 + 2 ^ k / 2) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
        ⟨(b.1 + 2 ^ k / 2) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ ↔
      (a.1 + 2 ^ k / 2) % 2 ^ k ≠ b.1 := by
  have h4 : 4 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hk)
  let h : ℕ := 2 ^ k / 2
  have h2h : 2 * h = 2 ^ k := by
    obtain ⟨r, hr⟩ : Even (2 ^ k) :=
      ⟨2 ^ (k - 1), by cases k with | zero => omega | succ k' => simp [pow_succ']; ring⟩
    dsimp [h]; omega
  let c : Fin (2 ^ k) := ⟨(a.1 + h) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
  let d : Fin (2 ^ k) := ⟨(b.1 + h) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
  constructor
  · intro hpgst heq
    have hb : b = ⟨(a.1 + h) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ := Fin.ext heq.symm
    have aux : ∀ {n : ℕ}, n = 2 * h → ∀ (a' c' d' : Fin n), a'.1 = a.1 → c'.1 = c.1 →
        d'.1 = d.1 → ¬ HasPrettyGoodPairStateTransfer (cycleGraph n) a'
          ⟨(a'.1 + h) % n, Nat.mod_lt _ (Fin.pos a')⟩ c' d' := by
      rintro n rfl a' c' d' _ _ _
      exact not_hasPrettyGoodPairStateTransfer_cycleGraph_antipodal (by omega) a' c' d'
    exact aux h2h.symm a c d rfl rfl rfl (hb ▸ hpgst)
  · intro hne
    obtain ⟨γ, t, _, _, htend⟩ := exists_universal_pgst_seq_cycleGraph_two_pow hk
    let step : Fin (2 ^ k) := ⟨h, by omega⟩
    have hstep2 : step + step = 0 := by
      ext; rw [Fin.val_add]; simp [step, show h + h = 2 ^ k by omega]
    have hca : c = a + step := by ext; simp [c, step, Fin.val_add]
    have hdb : d = b + step := by ext; simp [d, step, Fin.val_add]
    have hcd : c ≠ d := fun heq ↦ hab (add_right_cancel (b := step) (hca ▸ hdb ▸ heq))
    have hac : a ≠ c := fun heq ↦ by
      have h0 : step = 0 := add_left_cancel (a := a) (by rw [← hca, ← heq, add_zero])
      have := congrArg Fin.val h0; simp [step] at this; omega
    have had : a ≠ d := fun heq ↦ hne <| by
      have hb' : a + step = b := by rw [heq, hdb, add_assoc, hstep2, add_zero]
      simpa [step, Fin.val_add] using congrArg Fin.val hb'
    have hne_set : ({a, b} : Set (Fin (2 ^ k))) ≠ {c, d} := fun heq ↦
      (by simpa using (Set.ext_iff.mp heq a).mp (Set.mem_insert a _) : a = c ∨ a = d).elim hac had
    refine (hasPrettyGoodPairStateTransfer_def _ _ _ _ _).mpr ⟨γ, t,
      (hasPrettyGoodPairStateTransferWith_def _ _ _ _ _ _ _).mpr
        ⟨(areLinearlyIndependentPairs_iff _ _ _ _).mpr ⟨hab, hcd, hne_set⟩,
          tendsto_pi_nhds.mpr fun v ↦ ?_⟩⟩
    have hrow (u : Fin (2 ^ k)) :
        Filter.Tendsto (fun m ↦ (cycleGraph (2 ^ k)).quantumWalk (t m) v u) Filter.atTop
          (𝓝 (γ * if (u.1 + h) % 2 ^ k = v.1 then 1 else 0)) := by
      simp_rw [fun m ↦ (cycleGraph (2 ^ k)).quantumWalk_apply_comm (t m) v u]
      simpa [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, h] using
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp htend) u)) v
    have hstep_walk (m : ℕ) : ((cycleGraph (2 ^ k)).quantumWalk (t m) *ᵥ pairDiffVec a b) v =
        (cycleGraph (2 ^ k)).quantumWalk (t m) v a -
          (cycleGraph (2 ^ k)).quantumWalk (t m) v b := by
      rw [pairDiffVec_def, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single_one,
        Matrix.mulVec_single_one]; rfl
    have hrhs : γ * (if (a.1 + h) % 2 ^ k = v.1 then (1 : ℂ) else 0) -
        γ * (if (b.1 + h) % 2 ^ k = v.1 then (1 : ℂ) else 0) =
        (γ • (pairDiffVec c d : Fin (2 ^ k) → ℂ)) v := by
      have hc_iff : ((a.1 + h) % 2 ^ k = v.1) ↔ v = c := by simp [c, Fin.ext_iff, eq_comm]
      have hd_iff : ((b.1 + h) % 2 ^ k = v.1) ↔ v = d := by simp [d, Fin.ext_iff, eq_comm]
      simp only [hc_iff, hd_iff, Pi.smul_apply, pairDiffVec_apply, smul_eq_mul]; ring
    rw [← hrhs]; exact ((hrow a).sub (hrow b)).congr fun m ↦ (hstep_walk m).symm

private lemma cycleGraph_dyadic_branches_pgst {n a : ℕ} (hn : 3 ≤ n) (ha0 : 0 < a)
    (ha2 : 2 * a < n) (ha4 : 4 * a ≠ n)
    (hn_form : (∃ k : ℕ, 2 < k ∧ n = 2 ^ k) ∨
      (∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ Odd p ∧ n = 2 ^ k * p ∧ 2 ^ (k - 2) ∣ a)) :
    let m := n / 2
    ∃ (_ : 2 ≤ m) (hn_eq : n = 2 * m) (u v : Fin (m - 1)),
      (⟨a, by omega⟩ : Fin n) = ⟨u.1 + 1, by omega⟩ ∧
      (⟨n - a, by omega⟩ : Fin n) = ⟨n - 1 - u.1, by omega⟩ ∧
      (⟨n / 2 - a, by omega⟩ : Fin n) = ⟨v.1 + 1, by omega⟩ ∧
      (⟨n / 2 + a, by omega⟩ : Fin n) = ⟨n - 1 - v.1, by omega⟩ ∧
      (pathGraph (m - 1)).HasPrettyGoodStateTransfer u v := by
  have hpow (k : ℕ) (hk : 1 ≤ k) : 2 * 2 ^ (k - 1) = 2 ^ k := by
    cases k with | zero => omega | succ _ => simp [pow_succ']
  have hm2 : 2 ≤ n / 2 ∧ n = 2 * (n / 2) := by
    rcases hn_form with ⟨k, hk, rfl⟩ | ⟨k, p, hk, hp, hp_odd, rfl, _⟩
    · have h8 : 8 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hk)
      have := hpow k (by omega); omega
    · have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hp_odd; omega
      have h2k : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
      have h6 : 6 ≤ 2 ^ k * p := by nlinarith
      have h2p : 2 ^ k * p = 2 * (2 ^ (k - 1) * p) := by rw [← mul_assoc, hpow k hk]
      omega
  let m := n / 2
  let u : Fin (m - 1) := ⟨a - 1, by omega⟩
  let v : Fin (m - 1) := ⟨m - 1 - a, by omega⟩
  refine ⟨hm2.1, hm2.2, u, v, Fin.ext (by dsimp [u]; omega), Fin.ext (by dsimp [u]; omega),
    Fin.ext (by dsimp [v]; omega), Fin.ext (by dsimp [v]; omega), ?_⟩
  rw [hasPrettyGoodStateTransfer_pathGraph_iff]
  refine ⟨Fin.ne_of_val_ne (by dsimp [u, v]; omega), by dsimp [u, v]; omega, ?_⟩
  rcases hn_form with ⟨k, hk, rfl⟩ | ⟨k, p, hk, hp, hp_odd, rfl, hdvd⟩
  · have := hpow k (by omega); exact Or.inl ⟨k - 1, by omega, by omega⟩
  · refine Or.inr ⟨k - 1, p, hp, hp_odd, ?_, ?_⟩
    · have hm_eq : m = 2 ^ (k - 1) * p := by
        dsimp only [m]; rw [← hpow k hk, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
      rw [show m - 1 + 1 = m by omega, hm_eq]
    · simpa [u, show a - 1 + 1 = a by omega, show k - 1 - 1 = k - 2 by omega] using hdvd

/-- **Theorem `2c9`**: `cycleGraph n` (`3 ≤ n`) exhibits pair-PGST between `(a, n - a)` and
`(n / 2 - a, n / 2 + a)` whenever `0 < a`, `2 * a < n`, `4 * a ≠ n`, and either `n = 2 ^ k`
(`2 < k`) or `n = 2 ^ k * p` (`1 ≤ k`, `p` odd prime, `2 ^ (k - 2) ∣ a`). -/
theorem hasPrettyGoodPairStateTransfer_cycleGraph_of_dyadic {n a : ℕ} (hn : 3 ≤ n) (ha0 : 0 < a)
    (ha2 : 2 * a < n) (ha4 : 4 * a ≠ n)
    (hn_form : (∃ k : ℕ, 2 < k ∧ n = 2 ^ k) ∨
      (∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ Odd p ∧ n = 2 ^ k * p ∧ 2 ^ (k - 2) ∣ a)) :
    HasPrettyGoodPairStateTransfer (cycleGraph n)
      ⟨a, by omega⟩ ⟨n - a, by omega⟩ ⟨n / 2 - a, by omega⟩ ⟨n / 2 + a, by omega⟩ := by
  obtain ⟨hm2, hn_eq, u, v, h1, h2, h3, h4, hpgst⟩ :=
    cycleGraph_dyadic_branches_pgst hn ha0 ha2 ha4 hn_form
  rw [h1, h2, h3, h4]
  exact (isIsomorphicBranches_cycleBranch_of_eq hm2 hn_eq).hasPrettyGoodPairStateTransfer hpgst

end CyclePGSTConstructions

/-! ### 4. Complete Characterization of Pair-PGST (`ct1`) and PPST on Cycles -/

section CycleClassification

private lemma unit_circle_sum_eq_sum {z₁ z₂ z₃ z₄ : ℂ}
    (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1) (h3 : ‖z₃‖ = 1) (h4 : ‖z₄‖ = 1)
    (hne : z₁ ≠ z₂) (heq : z₁ + z₄ = z₂ + z₃) :
    (z₁ = z₃ ∧ z₄ = z₂) ∨ (z₄ = -z₁ ∧ z₃ = -z₂) := by
  by_cases hu : z₁ + z₄ = 0
  · right; exact ⟨eq_neg_of_add_eq_zero_right hu, eq_neg_of_add_eq_zero_right (heq.symm.trans hu)⟩
  · left
    have hmul_star (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
        star (x + y) * (x * y) = x + y := by
      have hs (z : ℂ) (hz : ‖z‖ = 1) : star z * z = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
          Complex.ofReal_one]
      calc star (x + y) * (x * y) = (star x * x) * y + x * (star y * y) := by rw [star_add]; ring
        _ = x + y := by rw [hs x hx, hs y hy]; ring
    have hne0 : star (z₂ + z₃) ≠ 0 := star_ne_zero.mpr (heq ▸ hu)
    have hmul : star (z₂ + z₃) * (z₁ * z₄) = star (z₂ + z₃) * (z₂ * z₃) := by
      calc star (z₂ + z₃) * (z₁ * z₄) = star (z₁ + z₄) * (z₁ * z₄) := by rw [heq]
        _ = z₁ + z₄ := hmul_star z₁ z₄ h1 h4
        _ = z₂ + z₃ := heq
        _ = star (z₂ + z₃) * (z₂ * z₃) := (hmul_star z₂ z₃ h2 h3).symm
    have hprod : z₁ * z₄ = z₂ * z₃ := mul_left_cancel₀ hne0 hmul
    have hfac : (z₁ - z₂) * (z₁ - z₃) = 0 := by
      calc (z₁ - z₂) * (z₁ - z₃) = z₁ ^ 2 - z₁ * (z₂ + z₃) + z₂ * z₃ := by ring
        _ = z₁ ^ 2 - z₁ * (z₁ + z₄) + z₁ * z₄ := by rw [← heq, hprod]
        _ = 0 := by ring
    have hz13 : z₁ = z₃ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))
    refine ⟨hz13, ?_⟩; subst hz13; linear_combination heq

private lemma pow_eq_one_of_tendsto_cos_shift {t : ℕ → ℝ} {p : ℕ} (hp : 2 ≤ p) {θ₀ : ℝ}
    {ξ : ℂ} (ht : ∀ s ∈ Finset.range p, Filter.Tendsto (fun m ↦ Complex.exp
      (Complex.I * (t m : ℂ) * ((2 * Real.cos (θ₀ + 2 * Real.pi * (s : ℝ) / (p : ℝ)) : ℝ) : ℂ)))
      Filter.atTop (𝓝 ξ)) : ξ ^ p = 1 := by
  have hprod : Filter.Tendsto (fun m ↦ ∏ s ∈ Finset.range p, Complex.exp (Complex.I * (t m : ℂ) *
      ((2 * Real.cos (θ₀ + 2 * Real.pi * (s : ℝ) / (p : ℝ)) : ℝ) : ℂ)))
      Filter.atTop (𝓝 (ξ ^ p)) := by simpa using tendsto_finsetProd (Finset.range p) ht
  have h1 (m : ℕ) : (∏ s ∈ Finset.range p, Complex.exp (Complex.I * (t m : ℂ) *
      ((2 * Real.cos (θ₀ + 2 * Real.pi * (s : ℝ) / (p : ℝ)) : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    have hsum0 : ∑ s ∈ Finset.range p,
        ((2 * Real.cos (θ₀ + 2 * Real.pi * (s : ℝ) / (p : ℝ)) : ℝ) : ℂ) = 0 := by
      simpa [Complex.ofReal_sum] using
        congrArg Complex.ofReal (Real.sum_two_mul_cos_add_two_pi_mul_div hp θ₀)
    rw [hsum0, mul_zero, Complex.exp_zero]
  exact tendsto_nhds_unique hprod (by simp_rw [h1]; exact tendsto_const_nhds)

private lemma cycleGraph_pairPGST_fourier_limit {n : ℕ} (hn : 3 ≤ n)
    {a b c d : Fin n} {γ : ℂ} {t : ℕ → ℝ}
    (hpgst : HasPrettyGoodPairStateTransferWith (cycleGraph n) a b c d γ t) :
    ∃ η : ℂ, (η = 1 ∨ η = -1) ∧
      ∀ r : ℕ, ¬ (n : ℤ) ∣ (r : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) →
        Filter.Tendsto (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) *
          ((2 * Real.cos (2 * Real.pi * (r : ℝ) / (n : ℝ)) : ℝ) : ℂ)))
          Filter.atTop (𝓝 (η * γ * (-1 : ℂ) ^ r)) := by
  have hsc := ((hasPrettyGoodPairStateTransfer_def (cycleGraph n) a b c d).mpr
    ⟨γ, t, hpgst⟩).arePairStronglyCospectral
  rw [arePairStronglyCospectral_def] at hsc
  obtain ⟨hlip, htend⟩ :=
    (hasPrettyGoodPairStateTransferWith_def (cycleGraph n) a b c d γ t).mp hpgst
  rw [areLinearlyIndependentPairs_def] at hlip
  obtain ⟨hab, _, hne_set⟩ := hlip
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  let w : ℕ → Fin n → ℂ :=
    fun r x ↦ ((cycleCosVec n r x : ℝ) : ℂ) + Complex.I * ((cycleSinVec n r x : ℝ) : ℂ)
  have hw_pow (r : ℕ) (x : Fin n) : w r x = ω ^ (r * x.1) := cycleFourier_ofReal_eq_exp_pow n r x
  have hω_norm (j : ℕ) : ‖ω ^ j‖ = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (j : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) =
        ((2 * Real.pi * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hω_ne (r : ℕ) (hndvd : ¬ (n : ℤ) ∣ (r : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ))) :
      w r a - w r b ≠ 0 := by
    rw [hw_pow, hw_pow, sub_ne_zero]
    exact (exp_pow_eq_exp_pow_iff (n := n) (by omega) r a.1 b.1).not.mpr hndvd
  have hwalk_tend (r : ℕ) :
      Filter.Tendsto (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) *
          ((2 * Real.cos (2 * Real.pi * (r : ℝ) / (n : ℝ)) : ℝ) : ℂ)) * (w r a - w r b))
        Filter.atTop (𝓝 (γ * (w r c - w r d))) := by
    set θr : ℝ := 2 * Real.cos (2 * Real.pi * (r : ℝ) / (n : ℝ))
    have h1 :=
      (cycleGraph n).quantumWalk_mulVec_of_adjMatrix_mulVec (adjMatrix_mulVec_cycleCosVec hn r)
    have h2 :=
      (cycleGraph n).quantumWalk_mulVec_of_adjMatrix_mulVec (adjMatrix_mulVec_cycleSinVec hn r)
    have hw_walk (m : ℕ) : (cycleGraph n).quantumWalk (t m) *ᵥ w r =
        Complex.exp (Complex.I * (t m : ℂ) * (θr : ℂ)) • w r := by
      have hdecomp : w r = (fun x ↦ ((cycleCosVec n r x : ℝ) : ℂ)) +
          Complex.I • (fun x ↦ ((cycleSinVec n r x : ℝ) : ℂ)) := by ext x; simp [w]
      rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, h1 (t m), h2 (t m), smul_add,
        smul_comm Complex.I]
    have hdot_lhs (m : ℕ) : w r ⬝ᵥ ((cycleGraph n).quantumWalk (t m) *ᵥ pairDiffVec a b) =
        Complex.exp (Complex.I * (t m : ℂ) * (θr : ℂ)) * (w r a - w r b) := by
      rw [Matrix.dotProduct_mulVec]; nth_rw 1 [← (cycleGraph n).quantumWalk_transpose (t m)]
      rw [Matrix.vecMul_transpose, hw_walk m, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_pairDiffVec]
    have hdot_rhs : w r ⬝ᵥ (γ • (pairDiffVec c d : Fin n → ℂ)) = γ * (w r c - w r d) := by
      rw [dotProduct_smul, smul_eq_mul, dotProduct_pairDiffVec]
    have hcont : Continuous (fun z : Fin n → ℂ ↦ w r ⬝ᵥ z) := by simp only [dotProduct]; fun_prop
    simpa only [Function.comp_def, hdot_lhs, hdot_rhs] using (hcont.tendsto _).comp htend
  set θ₁ : ℝ := 2 * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ))
  have hcos_sc : w 1 a - w 1 b = w 1 c - w 1 d ∨ w 1 a - w 1 b = -(w 1 c - w 1 d) := by
    have hsc_vec (v : Fin n → ℝ) (hv : (cycleGraph n).spectralProj θ₁ *ᵥ v = v) (σ : ℝ)
        (hσ : (cycleGraph n).spectralProj θ₁ *ᵥ pairDiffVec a b =
          σ • ((cycleGraph n).spectralProj θ₁ *ᵥ pairDiffVec c d)) :
        ((v a : ℝ) : ℂ) - (v b : ℝ) = (σ : ℂ) * (((v c : ℝ) : ℂ) - (v d : ℝ)) := by
      exact_mod_cast (by
        rw [dotProduct_spectralProj_pairDiffVec (cycleGraph n) hv a b,
          dotProduct_spectralProj_pairDiffVec (cycleGraph n) hv c d,
          hσ, smul_dotProduct, smul_eq_mul] : v a - v b = σ * (v c - v d))
    have hfc := (cycleGraph n).spectralProj_mulVec_eq_self (adjMatrix_mulVec_cycleCosVec hn 1)
    have hfs := (cycleGraph n).spectralProj_mulVec_eq_self (adjMatrix_mulVec_cycleSinVec hn 1)
    rcases hsc θ₁ with hplus | hminus
    · left
      have hc := hsc_vec _ hfc 1 (by simpa using hplus)
      have hs := hsc_vec _ hfs 1 (by simpa using hplus)
      simp only [w, cycleCosVec_apply, cycleSinVec_apply, Nat.cast_one, mul_one,
        Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_one] at hc hs ⊢
      linear_combination hc + Complex.I * hs
    · right
      have hc := hsc_vec _ hfc (-1) (by simpa using hminus)
      have hs := hsc_vec _ hfs (-1) (by simpa using hminus)
      simp only [w, cycleCosVec_apply, cycleSinVec_apply, Nat.cast_one, mul_one,
        Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_neg, Complex.ofReal_one] at hc hs ⊢
      linear_combination hc + Complex.I * hs
  have hω_ne_ab : ω ^ a.1 ≠ ω ^ b.1 := by
    simpa [hw_pow, one_mul, sub_ne_zero] using
      hω_ne 1 fun hdvd ↦ hab (int_dvd_sub_eq_of_lt (by simpa using hdvd))
  have hω_inj (x y : Fin n) (hxy : ω ^ x.1 = ω ^ y.1) : x = y := int_dvd_sub_eq_of_lt <| by
    simpa using (exp_pow_eq_exp_pow_iff (n := n) (by omega) 1 x.1 y.1).mp (by simpa using hxy)
  have hrel : ∃ η : ℂ, (η = 1 ∨ η = -1) ∧
      ∀ r : ℕ, w r c - w r d = (η * (-1 : ℂ) ^ r) * (w r a - w r b) := by
    have hw_r (r : ℕ) (x : Fin n) : w r x = (ω ^ x.1) ^ r := by rw [hw_pow, mul_comm, pow_mul]
    simp only [hw_pow, one_mul] at hcos_sc
    rcases hcos_sc with hplus | hminus
    · rcases unit_circle_sum_eq_sum (hω_norm a.1) (hω_norm b.1) (hω_norm c.1) (hω_norm d.1)
          hω_ne_ab (by linear_combination hplus) with ⟨hac, hdb⟩ | ⟨hda, hcb⟩
      · exact absurd (by rw [hω_inj a c hac, hω_inj d b hdb]) hne_set
      · exact ⟨-1, Or.inr rfl, fun r ↦ by
          rw [hw_r, hw_r, hw_r, hw_r, hcb, hda, neg_eq_neg_one_mul (ω ^ b.1),
            neg_eq_neg_one_mul (ω ^ a.1), mul_pow, mul_pow]; ring⟩
    · rcases unit_circle_sum_eq_sum (hω_norm a.1) (hω_norm b.1) (hω_norm d.1) (hω_norm c.1)
          hω_ne_ab (by linear_combination hminus) with ⟨had, hcb⟩ | ⟨hca, hdb⟩
      · exact absurd (by rw [hω_inj a d had, hω_inj c b hcb, Set.pair_comm]) hne_set
      · exact ⟨1, Or.inl rfl, fun r ↦ by
          rw [hw_r, hw_r, hw_r, hw_r, hca, hdb, neg_eq_neg_one_mul (ω ^ a.1),
            neg_eq_neg_one_mul (ω ^ b.1), mul_pow, mul_pow]; ring⟩
  obtain ⟨η, hη, hη_eq⟩ := hrel
  refine ⟨η, hη, fun r hr_ndvd ↦ ?_⟩
  have hne := hω_ne r hr_ndvd
  have heq_rhs : γ * (w r c - w r d) / (w r a - w r b) = η * γ * (-1 : ℂ) ^ r := by
    rw [hη_eq r, show γ * (η * (-1 : ℂ) ^ r * (w r a - w r b)) =
      (η * γ * (-1 : ℂ) ^ r) * (w r a - w r b) by ring, mul_div_cancel_right₀ _ hne]
  simpa only [mul_div_cancel_right₀ _ hne, heq_rhs] using (hwalk_tend r).div_const (w r a - w r b)

private lemma exists_cycleBranch_shift_of_even_diff {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m)
    {x y : Fin (2 * m)} (hxy_ne : x ≠ y) (hpar : x.1 % 2 = y.1 % 2)
    (hxy_antip : y ≠ ⟨(x.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩) :
    ∃ (i : Fin (m - 1)) (φ : cycleGraph (2 * m) ≃g cycleGraph (2 * m)),
      (φ x = cycleBranchLeft m i ∧ φ y = cycleBranchRight m i) ∨
      (φ y = cycleBranchLeft m i ∧ φ x = cycleBranchRight m i) := by
  have hsub (u v : Fin (2 * m)) (huv_ne : u ≠ v) (huv_par : u.1 % 2 = v.1 % 2)
      (hdiff_lt : (v - u).1 < m) :
      ∃ (i : Fin (m - 1)) (φ : cycleGraph (2 * m) ≃g cycleGraph (2 * m)),
        φ u = cycleBranchLeft m i ∧ φ v = cycleBranchRight m i := by
    have hdiff_pos : 0 < (v - u).1 :=
      Nat.pos_of_ne_zero fun h0 ↦ huv_ne (sub_eq_zero.mp (Fin.ext h0)).symm
    have hdiff_even : Even (v - u).1 := by
      rw [Fin.val_sub]; by_cases hle : u.1 ≤ v.1
      · rw [show 2 * m - u.1 + v.1 = (v.1 - u.1) + 2 * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; exact Nat.even_iff.mpr (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.even_iff.mpr (by omega)
    obtain ⟨t, ht⟩ := hdiff_even
    let i : Fin (m - 1) := ⟨m - 1 - t, by omega⟩
    refine ⟨i, cycleShiftAddIso (cycleBranchLeft m i - u),
      by rw [cycleShiftAddIso_apply]; abel, ?_⟩
    have hdiff_br : cycleBranchRight m i - cycleBranchLeft m i = v - u := by
      ext; nth_rw 1 [Fin.val_sub]; simp only [cycleBranchRight, cycleBranchLeft, i]
      rw [show 2 * m - (m - 1 - t + 1) + (2 * m - 1 - (m - 1 - t)) = 2 * t + 2 * m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    rw [cycleShiftAddIso_apply, show v + (cycleBranchLeft m i - u) =
      cycleBranchLeft m i + (v - u) by abel, ← hdiff_br]; abel
  have hba_ne : (y - x).1 ≠ m := fun hbm ↦ hxy_antip <| by
    have hadd : y = ⟨m, by omega⟩ + x := eq_add_of_sub_eq (Fin.ext hbm)
    rw [hadd]; ext; simp [Fin.val_add, add_comm]
  rcases lt_or_gt_of_ne hba_ne with hlt | hgt
  · obtain ⟨i, φ, h1, h2⟩ := hsub x y hxy_ne hpar hlt; exact ⟨i, φ, Or.inl ⟨h1, h2⟩⟩
  · have hab_lt : (x - y).1 < m := by
      have hval := congrArg Fin.val (by abel : (x - y) + (y - x) = 0)
      rw [Fin.val_add] at hval
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hval
      have h1 := (x - y).isLt; have h2 := (y - x).isLt
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq; omega
    obtain ⟨i, φ, h1, h2⟩ := hsub y x hxy_ne.symm hpar.symm hab_lt
    exact ⟨i, φ, Or.inr ⟨h1, h2⟩⟩

private lemma not_dvd_half_of_ne_antipodal {n q : ℕ} (hq_odd : Odd q) (hn_eq : n = 2 * q)
    {a b : Fin n} (hδ_odd : ¬ (2 : ℤ) ∣ (a.1 : ℤ) - (b.1 : ℤ))
    (hb_antip : b ≠ ⟨(a.1 + q) % n, Nat.mod_lt _ (by omega)⟩) :
    ¬ (q : ℤ) ∣ (a.1 : ℤ) - (b.1 : ℤ) := by
  rintro ⟨t, ht⟩; apply hb_antip
  have ha_lt : (a.1 : ℤ) < 2 * q := by exact_mod_cast a.isLt.trans_eq hn_eq
  have hb_lt : (b.1 : ℤ) < 2 * q := by exact_mod_cast b.isLt.trans_eq hn_eq
  have hq0 : (0 : ℤ) < q := by obtain ⟨r, rfl⟩ := hq_odd; omega
  have ht_bd : -1 ≤ t ∧ t ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  rcases (by omega : t = -1 ∨ t = 0 ∨ t = 1) with rfl | rfl | rfl
  · ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · exfalso; exact hδ_odd ⟨0, by linarith⟩
  · ext; dsimp only; rw [show a.1 + q = b.1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

private lemma not_dvd_add_mul_of_not_dvd {n d M j s : ℕ} {δ : ℤ}
    (hdn : d ∣ n) (hdM : d ∣ M) (hcop : IsCoprime (d : ℤ) (j : ℤ)) (hndvd : ¬ (d : ℤ) ∣ δ) :
    ¬ (n : ℤ) ∣ ((j + M * s : ℕ) : ℤ) * δ := by
  intro hdvd
  have hd_all : (d : ℤ) ∣ (j : ℤ) * δ + (M : ℤ) * (s : ℤ) * δ := by
    convert dvd_trans (Int.natCast_dvd_natCast.mpr hdn) hdvd using 1; push_cast; ring
  exact hndvd <| hcop.dvd_of_dvd_mul_left <| (Int.dvd_add_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdM) _) _)).mp hd_all

private lemma exists_odd_prime_factor_ndvd {n k q : ℕ} {a b : Fin n} (hk1 : 1 ≤ k)
    (hq_odd : Odd q) (hq1 : q ≠ 1) (hq_not_prime : ¬ q.Prime) (hnq : n = 2 ^ k * q)
    (hδ_odd : ¬ (2 : ℤ) ∣ (a.1 : ℤ) - (b.1 : ℤ))
    (hb_antip : k = 1 → b ≠ ⟨(a.1 + q) % n, Nat.mod_lt _ (by omega)⟩) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ q ∧
      ∀ j : ℕ, j = 1 ∨ j = 2 → ∀ s : ℕ,
        ¬ (n : ℤ) ∣ ((j + (n / p) * s : ℕ) : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) := by
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have hn_2q : n = 2 * q := by simpa using hnq
    have hq_ndvd := not_dvd_half_of_ne_antipodal hq_odd hn_2q hδ_odd (hb_antip rfl)
    have hM_eq (p : ℕ) (hp : p ∣ q) : n / p = 2 * (q / p) := by
      rw [hn_2q, Nat.mul_div_assoc _ hp]
    have hcop_q (d j : ℕ) (hd : Odd d) (hj : j = 1 ∨ j = 2) : IsCoprime (d : ℤ) (j : ℤ) := by
      rcases hj with rfl | rfl
      · rw [Nat.cast_one]; exact isCoprime_one_right
      · exact (Nat.coprime_two_right.mpr hd).isCoprime
    let p₁ := q.minFac
    have hp₁ : p₁.Prime := Nat.minFac_prime hq1
    have hp₁_dvd : p₁ ∣ q := q.minFac_dvd
    have hp₁_odd : Odd p₁ := hq_odd.of_dvd_nat hp₁_dvd
    by_cases hq' : ¬ ((q / p₁ : ℕ) : ℤ) ∣ ((a.1 : ℤ) - (b.1 : ℤ))
    · exact ⟨p₁, hp₁, hp₁_odd, hp₁_dvd, fun j hj s ↦ not_dvd_add_mul_of_not_dvd
        (hn_2q ▸ dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hp₁_dvd) 2)
        (hM_eq p₁ hp₁_dvd ▸ dvd_mul_left _ _)
        (hcop_q _ _ (hq_odd.of_dvd_nat (Nat.div_dvd_of_dvd hp₁_dvd)) hj) hq'⟩
    · push Not at hq'
      by_cases hp₁_q₁ : p₁ ∣ q / p₁
      · refine ⟨p₁, hp₁, hp₁_odd, hp₁_dvd, fun j hj s hdvd ↦ ?_⟩
        have hMn_dvd : (n : ℤ) ∣ ((n / p₁ : ℕ) : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) := by
          obtain ⟨r, hr⟩ := hp₁_q₁; obtain ⟨t, ht⟩ := hq'
          have hq_eq : q = p₁ * (q / p₁) := (Nat.mul_div_cancel' hp₁_dvd).symm
          have h_nat : (n : ℤ) = 2 * (p₁ : ℤ) * ((q / p₁ : ℕ) : ℤ) := by
            have hn_nat : n = 2 * p₁ * (q / p₁) := by rw [hn_2q]; nth_rw 1 [hq_eq]; ring
            exact_mod_cast hn_nat
          have hrZ : ((q / p₁ : ℕ) : ℤ) = (p₁ : ℤ) * (r : ℤ) := by exact_mod_cast hr
          refine ⟨(r : ℤ) * t, ?_⟩
          rw [hM_eq p₁ hp₁_dvd]; push_cast; rw [ht, h_nat]
          calc 2 * ((q / p₁ : ℕ) : ℤ) * (((q / p₁ : ℕ) : ℤ) * t)
              = 2 * ((p₁ : ℤ) * (r : ℤ)) * (((q / p₁ : ℕ) : ℤ) * t) := by rw [← hrZ]
            _ = 2 * (p₁ : ℤ) * ((q / p₁ : ℕ) : ℤ) * ((r : ℤ) * t) := by ring
        have hadd : (((j + (n / p₁) * s : ℕ) : ℤ)) * ((a.1 : ℤ) - (b.1 : ℤ)) =
            (j : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) +
              ((n / p₁ : ℕ) : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) * (s : ℤ) := by push_cast; ring
        have hqj : (q : ℤ) ∣ (j : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) := dvd_trans
          (by rw [hn_2q]; push_cast; exact dvd_mul_left _ _)
          ((Int.dvd_add_left (dvd_mul_of_dvd_left hMn_dvd _)).mp (hadd ▸ hdvd))
        exact hq_ndvd ((hcop_q q j hq_odd hj).dvd_of_dvd_mul_left hqj)
      · have hq₁_gt1 : 1 < q / p₁ := by
          have hprod := Nat.mul_div_cancel' hp₁_dvd
          by_contra hle
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.not_lt.mp hle) with h0 | h1
          · rw [h0, mul_zero] at hprod; subst hprod; exact absurd hq_odd (by decide)
          · rw [h1, mul_one] at hprod; exact hq_not_prime (hprod ▸ hp₁)
        let p₂ := (q / p₁).minFac
        have hp₂ : p₂.Prime := Nat.minFac_prime (by omega)
        have hp₂_dvd₁ : p₂ ∣ q / p₁ := Nat.minFac_dvd _
        have hp₂_dvd : p₂ ∣ q := dvd_trans hp₂_dvd₁ (Nat.div_dvd_of_dvd hp₁_dvd)
        have hq₂_ndvd : ¬ ((q / p₂ : ℕ) : ℤ) ∣ ((a.1 : ℤ) - (b.1 : ℤ)) := fun h2 ↦ by
          have hp₁_q₂ : p₁ ∣ q / p₂ := by
            have := Nat.mul_div_assoc p₁ hp₂_dvd₁
            rw [Nat.mul_div_cancel' hp₁_dvd] at this; exact ⟨_, this⟩
          have hmul := (hp₁.coprime_iff_not_dvd.mpr hp₁_q₁).isCoprime.mul_dvd
            (dvd_trans (Int.natCast_dvd_natCast.mpr hp₁_q₂) h2) hq'
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hp₁_dvd] at hmul; exact hq_ndvd hmul
        exact ⟨p₂, hp₂, hq_odd.of_dvd_nat hp₂_dvd, hp₂_dvd, fun j hj s ↦
          not_dvd_add_mul_of_not_dvd
            (hn_2q ▸ dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hp₂_dvd) 2)
            (hM_eq p₂ hp₂_dvd ▸ dvd_mul_left _ _)
            (hcop_q _ _ (hq_odd.of_dvd_nat (Nat.div_dvd_of_dvd hp₂_dvd)) hj) hq₂_ndvd⟩
  · let p := q.minFac
    have hp : p.Prime := Nat.minFac_prime hq1
    have hp_dvd : p ∣ q := q.minFac_dvd
    refine ⟨p, hp, hq_odd.of_dvd_nat hp_dvd, hp_dvd, fun j hj s hdvd ↦ ?_⟩
    have h4_n : 4 ∣ n := by
      rw [hnq, show k = (k - 2) + 2 by omega, pow_add, pow_two]
      exact dvd_mul_of_dvd_left (dvd_mul_left 4 _) q
    have h4_M : 4 ∣ n / p := by
      rw [hnq, Nat.mul_div_assoc _ hp_dvd, show k = (k - 2) + 2 by omega, pow_add, pow_two]
      exact dvd_mul_of_dvd_left (dvd_mul_left 4 _) _
    have hadd : (((j + (n / p) * s : ℕ) : ℤ)) * ((a.1 : ℤ) - (b.1 : ℤ)) =
        (j : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) +
          ((n / p : ℕ) : ℤ) * ((s : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ))) := by push_cast; ring
    have h4_j : (4 : ℤ) ∣ (j : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) := (Int.dvd_add_left
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h4_M) _)).mp
        (hadd ▸ dvd_trans (Int.natCast_dvd_natCast.mpr h4_n) hdvd)
    rcases hj with rfl | rfl
    · exact hδ_odd (dvd_trans ⟨2, rfl⟩ (by simpa using h4_j))
    · obtain ⟨t, ht⟩ := h4_j; norm_num at ht; exact hδ_odd ⟨t, by linarith⟩

/-- **Theorem `ct1` (complete characterization of pair-PGST on cycles)**:
for `3 ≤ n`, `cycleGraph n` admits pretty good pair state transfer between some pair of vertex
pairs if and only if `n = 2 ^ k` (`1 ≤ k`) or `n = 2 ^ k * p` (`1 ≤ k`, `p` an odd prime). -/
theorem hasPrettyGoodPairStateTransfer_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) :
    (∃ a b c d : Fin n, HasPrettyGoodPairStateTransfer (cycleGraph n) a b c d) ↔
      (∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k) ∨
        (∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ Odd p ∧ n = 2 ^ k * p) := by
  constructor
  · rintro ⟨a, b, c, d, h⟩
    by_contra hnot; rw [not_or] at hnot
    rcases Nat.even_or_odd n with heven | hodd
    · obtain ⟨m, hm_eq⟩ := heven
      have hn_2m : n = 2 * m := by omega
      have hm2 : 2 ≤ m := by omega
      have hb_antip : b ≠ ⟨(a.1 + m) % n, Nat.mod_lt _ (by omega)⟩ := fun hb_eq ↦ by
        subst hn_2m
        exact not_hasPrettyGoodPairStateTransfer_cycleGraph_antipodal hm2 a c d (hb_eq ▸ h)
      by_cases hpar : a.1 % 2 = b.1 % 2
      · subst hn_2m
        have : NeZero (2 * m) := ⟨by omega⟩
        obtain ⟨γ', t', hpgst'⟩ :=
          (hasPrettyGoodPairStateTransfer_def (cycleGraph (2 * m)) a b c d).mp h
        have hlip := ((hasPrettyGoodPairStateTransferWith_def (cycleGraph (2 * m)) a b c d γ'
          t').mp hpgst').1
        rw [areLinearlyIndependentPairs_def] at hlip
        obtain ⟨i, φ, hs⟩ := exists_cycleBranch_shift_of_even_diff hm2 hlip.1 hpar hb_antip
        have hsh : HasPrettyGoodPairStateTransfer (cycleGraph (2 * m))
            (cycleBranchLeft m i) (cycleBranchRight m i) (φ c) (φ d) := by
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1 ▸ h2 ▸ h.map_aut φ
          · exact h1 ▸ h2 ▸ h.swap_left.map_aut φ
        obtain ⟨j, _, _, hpgst_path⟩ :=
          (isIsomorphicBranches_cycleBranch hm2).exists_hasPrettyGoodStateTransfer_of_pair hsh
        rw [hasPrettyGoodStateTransfer_pathGraph_iff] at hpgst_path
        rcases hpgst_path.2.2 with ⟨k', _, hm_pow⟩ | ⟨k', p, hp, hp_odd, hm_eq', _⟩
        · exact hnot.1 ⟨k' + 1, by omega, by rw [pow_succ']; omega⟩
        · exact hnot.2 ⟨k' + 1, p, by omega, hp, hp_odd, by
            rw [pow_succ', mul_assoc, show 2 ^ k' * p = m by omega]⟩
      · obtain ⟨k, q, hq_odd, hnq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
        have hk1 : 1 ≤ k := by
          by_contra hk0; have hk_eq : k = 0 := by omega
          subst hk_eq; simp only [pow_zero, one_mul] at hnq; obtain ⟨r, hr⟩ := hq_odd; omega
        have hq1 : q ≠ 1 := fun hq_eq ↦ hnot.1 ⟨k, hk1, by rwa [hq_eq, mul_one] at hnq⟩
        have hq_not_prime : ¬ q.Prime := fun hqp ↦ hnot.2 ⟨k, q, hk1, hqp, hq_odd, hnq⟩
        have hδ_odd : ¬ (2 : ℤ) ∣ ((a.1 : ℤ) - (b.1 : ℤ)) := fun h2 ↦
          hpar (Int.ofNat.inj (by omega : (a.1 % 2 : ℤ) = (b.1 % 2 : ℤ)))
        obtain ⟨p, hp, hp_odd, hp_dvd, hp_ndvd⟩ :=
          exists_odd_prime_factor_ndvd hk1 hq_odd hq1 hq_not_prime hnq hδ_odd
            (fun hk_eq ↦ by have hmq : m = q := by rw [hk_eq, pow_one] at hnq; omega
                            simpa [hmq] using hb_antip)
        obtain ⟨γ, t, hpgst⟩ := (hasPrettyGoodPairStateTransfer_def (cycleGraph n) a b c d).mp h
        obtain ⟨η, _, hη⟩ := cycleGraph_pairPGST_fourier_limit hn hpgst
        let M : ℕ := n / p
        have hMp : M * p = n := Nat.div_mul_cancel (hnq ▸ dvd_mul_of_dvd_right hp_dvd (2 ^ k))
        have hM_even : Even M := by
          have hM_eq : M = 2 ^ k * (q / p) := by dsimp [M]; rw [hnq, Nat.mul_div_assoc _ hp_dvd]
          have h2_dvd : 2 ∣ 2 ^ k := by cases k with | zero => omega | succ _ => simp [pow_succ']
          exact even_iff_two_dvd.mpr (hM_eq ▸ dvd_mul_of_dvd_left h2_dvd _)
        have harg_eq (j s : ℕ) : 2 * Real.pi * ((j + M * s : ℕ) : ℝ) / (n : ℝ) =
            2 * Real.pi * (j : ℝ) / (n : ℝ) + 2 * Real.pi * (s : ℝ) / (p : ℝ) := by
          have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have hM0 : (M : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr fun h0 ↦ by rw [h0, zero_mul] at hMp; omega
          have hnR : (n : ℝ) = (M : ℝ) * (p : ℝ) := by exact_mod_cast hMp.symm
          push_cast; rw [hnR]; field_simp [hp0, hM0]
        have hpow_M (s : ℕ) : (-1 : ℂ) ^ (M * s) = 1 := by
          obtain ⟨u, hu⟩ := hM_even
          rw [show M * s = 2 * (u * s) by rw [hu]; ring, pow_mul, neg_one_sq, one_pow]
        have h_odd : (-η * γ) ^ p = 1 := by
          refine pow_eq_one_of_tendsto_cos_shift (t := t) hp.two_le
            (θ₀ := 2 * Real.pi / (n : ℝ)) fun s _ ↦ ?_
          have harg' := harg_eq 1 s; rw [Nat.cast_one, mul_one] at harg'
          have hsign : η * γ * (-1 : ℂ) ^ (1 + M * s) = -η * γ := by
            rw [pow_add, pow_one, hpow_M s]; ring
          simpa only [← harg', hsign] using hη (1 + M * s) (hp_ndvd 1 (Or.inl rfl) s)
        have h_even : (η * γ) ^ p = 1 := by
          refine pow_eq_one_of_tendsto_cos_shift (t := t) hp.two_le
            (θ₀ := 2 * Real.pi * ((2 : ℕ) : ℝ) / (n : ℝ)) fun s _ ↦ ?_
          have hsign : η * γ * (-1 : ℂ) ^ (2 + M * s) = η * γ := by
            rw [pow_add, neg_one_sq, hpow_M s]; ring
          simpa only [← harg_eq 2 s, hsign] using hη (2 + M * s) (hp_ndvd 2 (Or.inr rfl) s)
        have hcontra : (1 : ℂ) = -1 := calc (1 : ℂ) = (-η * γ) ^ p := h_odd.symm
          _ = (-(η * γ)) ^ p := by ring_nf
          _ = -((η * γ) ^ p) := hp_odd.neg_pow _
          _ = -1 := by rw [h_even]
        norm_num at hcontra
    · exact not_hasPrettyGoodPairStateTransfer_cycleGraph_odd hn hodd a b c d h
  · rintro (⟨k, hk1, rfl⟩ | ⟨k, p, hk1, hp, hp_odd, rfl⟩)
    · have hk2 : 2 ≤ k := by
        by_contra hlt; have hk_eq : k = 1 := by omega
        subst hk_eq; norm_num at hn
      have h4 : 4 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hk2)
      let b : Fin (2 ^ k) := ⟨1, by omega⟩
      have hne : (0 + 2 ^ k / 2) % 2 ^ k ≠ b.1 := by
        dsimp [b]; rw [zero_add, Nat.mod_eq_of_lt (Nat.div_lt_self (by omega) (by omega))]; omega
      exact ⟨0, b, _, _, (hasPrettyGoodPairStateTransfer_cycleGraph_two_pow_iff hk2
        (Fin.ne_of_val_ne (by simp [b]))).mpr hne⟩
    · have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hp_odd; omega
      let a : ℕ := 2 ^ (k - 2)
      have ha4_lt : 4 * a < 2 ^ k * p := by
        rcases eq_or_lt_of_le hk1 with rfl | hk2
        · simp [a]; omega
        · have hpow : 4 * 2 ^ (k - 2) = 2 ^ k := by
            rw [show k = (k - 2) + 2 by omega, pow_add]; norm_num; ring
          have ha1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by omega)
          dsimp [a]; rw [← hpow]; nlinarith
      exact ⟨_, _, _, _, hasPrettyGoodPairStateTransfer_cycleGraph_of_dyadic hn (by positivity)
        (by omega) (by omega) (Or.inr ⟨k, p, hk1, hp, hp_odd, rfl, dvd_refl _⟩)⟩

/-- Counterexample on `C_4` to the Case 2 proof step of Theorem `ct1`: `(0, 1)` has odd distance
and admits pair-PGST, the rotation `x ↦ x + 1` sends `0 ↦ 1`, yet `(0, 2)` has no pair-PGST. -/
theorem ct1_case2_rotation_counterexample :
    ∃ f : cycleGraph 4 ≃g cycleGraph 4,
      f 0 = 1 ∧ HasPrettyGoodPairStateTransfer (cycleGraph 4) 0 1 2 3 ∧
      ∀ c d : Fin 4, ¬ HasPrettyGoodPairStateTransfer (cycleGraph 4) 0 (f 1) c d := by
  let f : cycleGraph 4 ≃g cycleGraph 4 :=
    { toEquiv := Equiv.addRight (1 : Fin 4)
      map_rel_iff' := by intro x y; simp [cycleGraph_adj'] }
  refine ⟨f, by decide, HasPerfectPairStateTransfer.hasPrettyGoodPairStateTransfer
    ((hasPerfectPairStateTransfer_def (cycleGraph 4) 0 1 2 3).mpr
      ⟨_, hasPerfectPairStateTransferAt_cycleGraph_four⟩), fun c d h ↦ ?_⟩
  exact not_hasPrettyGoodPairStateTransfer_cycleGraph_antipodal (m := 2) (by omega) 0 c d
    (by simpa [f] using h)

private lemma exists_pathGraph_pst_of_cycle_even_diff {m : ℕ}
    (hm : 2 ≤ m) {a b c d : Fin (2 * m)} (hpar : a.1 % 2 = b.1 % 2)
    (hppst : HasPerfectPairStateTransfer (cycleGraph (2 * m)) a b c d) :
    ∃ u v : Fin (m - 1), (pathGraph (m - 1)).HasPerfectStateTransfer u v := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hpgst := hppst.hasPrettyGoodPairStateTransfer
  obtain ⟨γ', t', hpgst'⟩ :=
    (hasPrettyGoodPairStateTransfer_def (cycleGraph (2 * m)) a b c d).mp hpgst
  have hlip :=
    ((hasPrettyGoodPairStateTransferWith_def (cycleGraph (2 * m)) a b c d γ' t').mp hpgst').1
  rw [areLinearlyIndependentPairs_def] at hlip
  have hb_antip : b ≠ ⟨(a.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ := fun hb_eq ↦
    not_hasPrettyGoodPairStateTransfer_cycleGraph_antipodal hm a c d (hb_eq ▸ hpgst)
  obtain ⟨i, φ, hs⟩ := exists_cycleBranch_shift_of_even_diff hm hlip.1 hpar hb_antip
  have hsh : HasPerfectPairStateTransfer (cycleGraph (2 * m))
      (cycleBranchLeft m i) (cycleBranchRight m i) (φ c) (φ d) := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1 ▸ h2 ▸ hppst.map_aut φ
    · exact h1 ▸ h2 ▸ hppst.swap_left.map_aut φ
  obtain ⟨j, hj⟩ :=
    exists_hasPerfectStateTransfer_of_pair (isIsomorphicBranches_cycleBranch hm) hsh
  exact ⟨i, j, hj⟩

private lemma cycleGraph_fourier_of_ppstAt_odd_parity {n : ℕ} (hn : 3 ≤ n) {a b c d : Fin n}
    {τ : ℝ} (hτ : HasPerfectPairStateTransferAt (cycleGraph n) a b c d τ)
    (hpar : a.1 % 2 ≠ b.1 % 2) :
    (¬ (2 : ℤ) ∣ (a.1 : ℤ) - (b.1 : ℤ)) ∧
      ∃ η γ₀ : ℂ, (η = 1 ∨ η = -1) ∧
        ∀ r : ℕ, ¬ (n : ℤ) ∣ (r : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) →
          Complex.exp (Complex.I * (τ : ℂ) *
            ((2 * Real.cos (2 * Real.pi * (r : ℝ) / (n : ℝ)) : ℝ) : ℂ)) =
            η * γ₀ * (-1 : ℂ) ^ r := by
  refine ⟨fun h2 ↦ hpar (Int.ofNat.inj (by omega : (a.1 % 2 : ℤ) = (b.1 % 2 : ℤ))), ?_⟩
  obtain ⟨γ₀, hpgst⟩ := ((hasPerfectPairStateTransferAt_iff_weighted (cycleGraph n) a b c d τ).mp
    hτ).hasWeightedPairPGSTWith
  obtain ⟨η, hη, hfourier⟩ := cycleGraph_pairPGST_fourier_limit hn
    ((hasPrettyGoodPairStateTransferWith_iff_weighted (cycleGraph n) a b c d γ₀ _).mpr hpgst)
  exact ⟨η, γ₀, hη, fun r hr ↦ (tendsto_nhds_unique (hfourier r hr) tendsto_const_nhds).symm⟩

/-- **Complete characterization of PPST on cycles**: `cycleGraph n` (`3 ≤ n`) exhibits perfect
pair state transfer if and only if `n ∈ {4, 6, 8}`. -/
theorem hasPerfectPairStateTransfer_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) :
    (∃ a b c d : Fin n, HasPerfectPairStateTransfer (cycleGraph n) a b c d) ↔
      n ∈ ({4, 6, 8} : Finset ℕ) := by
  constructor
  · rintro ⟨a, b, c, d, hppst⟩
    obtain ⟨τ, _, hτ⟩ :=
      (hasPerfectPairStateTransfer_iff_exists_pos (cycleGraph n) a b c d).mp hppst
    have hτ' := hτ; rw [hasPerfectPairStateTransferAt_def, areLinearlyIndependentPairs_def] at hτ'
    have hset := (Real.natDegree_minpoly_two_mul_cos_two_pi_div_le_two_iff hn).mp <|
      hppst.isPairPeriodic.natDegree_minpoly_le_two
        (two_mul_cos_two_pi_div_mem_pairEigenvalueSupport hn hτ'.1.1)
    rcases (by simpa using hset :
        n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hppst.hasPrettyGoodPairStateTransfer
        (not_hasPrettyGoodPairStateTransfer_cycleGraph_odd (by omega) (by decide) a b c d)
    · simp
    · exact absurd hppst.hasPrettyGoodPairStateTransfer
        (not_hasPrettyGoodPairStateTransfer_cycleGraph_odd (by omega) (by decide) a b c d)
    · simp
    · simp
    · exfalso
      by_cases hpar : a.1 % 2 = b.1 % 2
      · obtain ⟨u, v, huv⟩ :=
          exists_pathGraph_pst_of_cycle_even_diff (m := 5) (by omega) hpar hppst
        exact not_hasPerfectStateTransfer_pathGraph_four u v huv
      · obtain ⟨h2_ndvd, η, γ₀, _, hfourier⟩ :=
          cycleGraph_fourier_of_ppstAt_odd_parity (by omega : 3 ≤ 10) hτ hpar
        have h5_ndvd : ¬ (5 : ℤ) ∣ ((a.1 : ℤ) - (b.1 : ℤ)) :=
          not_dvd_half_of_ne_antipodal ⟨2, rfl⟩ rfl h2_ndvd fun hb_eq ↦
            not_hasPrettyGoodPairStateTransfer_cycleGraph_antipodal (m := 5) (by omega) a c d
              (hb_eq ▸ hppst.hasPrettyGoodPairStateTransfer)
        have h10_odd (s : ℕ) :
            ¬ (10 : ℤ) ∣ ((1 + 2 * s : ℕ) : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) :=
          not_dvd_add_mul_of_not_dvd (by decide) (by decide) isCoprime_one_right h2_ndvd
        have hpow5 : (-η * γ₀) ^ 5 = 1 := by
          refine pow_eq_one_of_tendsto_cos_shift (t := fun _ ↦ τ) (p := 5) (by norm_num)
            (θ₀ := 2 * Real.pi / ((10 : ℕ) : ℝ)) fun s _ ↦ ?_
          have harg : 2 * Real.pi * ((1 + 2 * s : ℕ) : ℝ) / ((10 : ℕ) : ℝ) =
              2 * Real.pi / ((10 : ℕ) : ℝ) + 2 * Real.pi * (s : ℝ) / ((5 : ℕ) : ℝ) := by
            push_cast; ring
          have hsign : η * γ₀ * (-1 : ℂ) ^ (1 + 2 * s) = -η * γ₀ := by
            rw [pow_add, pow_one, pow_mul, neg_one_sq, one_pow]; ring
          have ht' := hfourier (1 + 2 * s) (h10_odd s)
          rw [harg, hsign] at ht'; rw [ht']; exact tendsto_const_nhds
        have hr1 : Complex.exp (Complex.I * (τ : ℂ) *
            ((2 * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / (10 : ℝ)) : ℝ) : ℂ)) = -η * γ₀ := by
          simpa using hfourier 1 (by simpa using h10_odd 0)
        have hr4 : Complex.exp (Complex.I * (τ : ℂ) *
            ((2 * Real.cos (2 * Real.pi * ((4 : ℕ) : ℝ) / (10 : ℝ)) : ℝ) : ℂ)) = η * γ₀ := by
          have h := hfourier 4 fun hdvd ↦ h5_ndvd
            ((by decide : IsCoprime (5 : ℤ) 4).dvd_of_dvd_mul_left (dvd_trans ⟨2, rfl⟩ hdvd))
          rwa [show η * γ₀ * (-1 : ℂ) ^ 4 = η * γ₀ by norm_num] at h
        have hcos4 : 2 * Real.cos (2 * Real.pi * ((4 : ℕ) : ℝ) / (10 : ℝ)) =
            -(2 * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / (10 : ℝ))) := by
          rw [show 2 * Real.pi * ((4 : ℕ) : ℝ) / (10 : ℝ) =
            Real.pi - 2 * Real.pi * ((1 : ℕ) : ℝ) / (10 : ℝ) by push_cast; ring, Real.cos_pi_sub]
          ring
        have hsq : (-η * γ₀) * (η * γ₀) = 1 := by
          rw [← hr1, ← hr4, hcos4, Complex.ofReal_neg, mul_neg, ← Complex.exp_add, add_neg_cancel,
            Complex.exp_zero]
        have hneg_sq : (-η * γ₀) ^ 2 = -1 := by linear_combination -hsq
        have heq1 : -η * γ₀ = 1 := by
          calc -η * γ₀ = ((-η * γ₀) ^ 2) ^ 2 * (-η * γ₀) := by rw [hneg_sq]; norm_num
            _ = (-η * γ₀) ^ 5 := by ring
            _ = 1 := hpow5
        have h1_neg1 : (1 : ℂ) = -1 := by rw [← hneg_sq, heq1, one_pow]
        norm_num at h1_neg1
    · exfalso
      by_cases hpar : a.1 % 2 = b.1 % 2
      · obtain ⟨u, v, huv⟩ :=
          exists_pathGraph_pst_of_cycle_even_diff (m := 6) (by omega) hpar hppst
        exact not_hasPerfectStateTransfer_pathGraph_five u v huv
      · obtain ⟨h2_ndvd, η, γ₀, hη, hfourier⟩ :=
          cycleGraph_fourier_of_ppstAt_odd_parity (by omega : 3 ≤ 12) hτ hpar
        have hη2 : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
        have hr1 : Complex.exp (Complex.I * (τ : ℂ) * (Real.sqrt 3 : ℂ)) = -η * γ₀ := by
          have h := hfourier 1 fun hdvd ↦ h2_ndvd (dvd_trans ⟨6, rfl⟩ (by simpa using hdvd))
          have hv : 2 * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / ((12 : ℕ) : ℝ)) =
              Real.sqrt 3 := by
            rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = Real.pi / 6 by
              push_cast; ring, Real.cos_pi_div_six]; ring
          rw [hv] at h; rw [h]; ring
        have hr5 : Complex.exp (Complex.I * (τ : ℂ) * (-Real.sqrt 3 : ℂ)) = -η * γ₀ := by
          have h := hfourier 5 fun hdvd ↦ h2_ndvd
            ((by decide : IsCoprime (2 : ℤ) 5).dvd_of_dvd_mul_left (dvd_trans ⟨6, rfl⟩ hdvd))
          have hv : 2 * Real.cos (2 * Real.pi * ((5 : ℕ) : ℝ) / ((12 : ℕ) : ℝ)) =
              -Real.sqrt 3 := by
            rw [show 2 * Real.pi * ((5 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) =
              Real.pi - Real.pi / 6 by push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_six]
            ring
          rw [hv, Complex.ofReal_neg] at h; rw [h]; norm_num
        have hr2 : Complex.exp (Complex.I * (τ : ℂ)) = η * γ₀ := by
          have h := hfourier 2 fun ⟨q, hq⟩ ↦ h2_ndvd ⟨3 * q, by norm_num at hq; linarith⟩
          have hv : 2 * Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / ((12 : ℕ) : ℝ)) = 1 := by
            rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = Real.pi / 3 by
              push_cast; ring, Real.cos_pi_div_three]; ring
          rw [hv, Complex.ofReal_one, mul_one] at h; rw [h]; norm_num
        have hγ_sq : γ₀ ^ 2 = 1 := by
          have hprod : (-η * γ₀) * (-η * γ₀) = 1 := by
            nth_rw 1 [← hr1, ← hr5]
            rw [← Complex.exp_add, ← mul_add, add_neg_cancel, mul_zero, Complex.exp_zero]
          linear_combination -γ₀ ^ 2 * hη2 + hprod
        have of_exp (x : ℝ) (hx : Complex.exp (2 * Complex.I * (x : ℂ)) = 1) :
            ∃ z : ℤ, x = (z : ℝ) * Real.pi := by
          obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp hx
          have hC : ((x : ℂ) - (z : ℂ) * Real.pi) * (2 * Complex.I) = 0 := by
            linear_combination hz
          exact ⟨z, by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hC).resolve_right
            (mul_ne_zero two_ne_zero Complex.I_ne_zero))⟩
        obtain ⟨k, hτk⟩ := of_exp τ <| by
          rw [show 2 * Complex.I * (τ : ℂ) = Complex.I * (τ : ℂ) + Complex.I * (τ : ℂ) by ring,
            Complex.exp_add, hr2]
          linear_combination γ₀ ^ 2 * hη2 + hγ_sq
        obtain ⟨l, hτl⟩ := of_exp (τ * Real.sqrt 3) <| by
          rw [show 2 * Complex.I * ((τ * Real.sqrt 3 : ℝ) : ℂ) = Complex.I * (τ : ℂ) *
              (Real.sqrt 3 : ℂ) - Complex.I * (τ : ℂ) * (-(Real.sqrt 3 : ℂ)) by push_cast; ring,
            Complex.exp_sub, hr1, hr5, div_self (by rw [← hr1]; exact Complex.exp_ne_zero _)]
        have hk0 : k ≠ 0 := fun hk0 ↦ by rw [hk0, Int.cast_zero, zero_mul] at hτk; linarith
        refine (Nat.Prime.irrational_sqrt Nat.prime_three) ⟨(l : ℚ) / (k : ℚ), ?_⟩
        push_cast; rw [div_eq_iff (Int.cast_ne_zero.mpr hk0)]
        apply mul_right_cancel₀ Real.pi_ne_zero
        calc ((l : ℝ) * Real.pi) = τ * Real.sqrt 3 := hτl.symm
          _ = ((k : ℝ) * Real.pi) * Real.sqrt 3 := by rw [← hτk]
          _ = (Real.sqrt 3 * (k : ℝ)) * Real.pi := by ring
  · intro hmem
    rcases (by simpa using hmem : n = 4 ∨ n = 6 ∨ n = 8) with rfl | rfl | rfl
    · exact ⟨0, 1, 2, 3, (hasPerfectPairStateTransfer_def _ _ _ _ _).mpr
        ⟨_, hasPerfectPairStateTransferAt_cycleGraph_four⟩⟩
    · exact ⟨1, 5, 2, 4, (hasPerfectPairStateTransfer_def _ _ _ _ _).mpr
        ⟨_, hasPerfectPairStateTransferAt_cycleGraph_six⟩⟩
    · exact ⟨1, 7, 3, 5, (hasPerfectPairStateTransfer_def _ _ _ _ _).mpr
        ⟨_, hasPerfectPairStateTransferAt_cycleGraph_eight⟩⟩

end CycleClassification

/-! ### 5. Cartesian Product, Join, and Corona Families with `C_n` -/

section CycleProductFamilies

private lemma isIsomorphicBranches_boxProd_right {U V : Type*} {K : SimpleGraph U}
    {H : SimpleGraph V} {ι₁ ι₂ : Unit → U}
    (h : IsIsomorphicBranches (⊥ : SimpleGraph Unit) K ι₁ ι₂) :
    IsIsomorphicBranches H (K □ H) (fun w ↦ (ι₁ (), w)) (fun w ↦ (ι₂ (), w)) := by
  rw [isIsomorphicBranches_def] at h ⊢
  refine ⟨fun _ _ hw ↦ (Prod.mk.inj hw).2, fun _ _ hw ↦ (Prod.mk.inj hw).2,
    fun _ _ hw ↦ h.2.2.1 () () (Prod.mk.inj hw).1,
    fun _ _ ↦ boxProd_adj_right, fun _ _ ↦ boxProd_adj_right, fun _ _ hadj ↦ ?_, ?_⟩
  · rw [boxProd_adj] at hadj
    rcases hadj with ⟨hK, _⟩ | ⟨_, heq⟩
    exacts [h.2.2.2.2.2.1 () () hK, h.2.2.1 () () heq]
  · rintro x ⟨u, z⟩ hy₁ hy₂
    have hu₁ : u ≠ ι₁ () := fun heq ↦ hy₁ z (by ext <;> simp [heq])
    have hu₂ : u ≠ ι₂ () := fun heq ↦ hy₂ z (by ext <;> simp [heq])
    rw [boxProd_adj, boxProd_adj]
    have hK := h.2.2.2.2.2.2 () u (fun _ ↦ hu₁) (fun _ ↦ hu₂)
    constructor
    · rintro (⟨h1, rfl⟩ | ⟨_, heq⟩); exacts [Or.inl ⟨hK.mp h1, rfl⟩, absurd heq.symm hu₁]
    · rintro (⟨h2, rfl⟩ | ⟨_, heq⟩); exacts [Or.inl ⟨hK.mpr h2, rfl⟩, absurd heq.symm hu₂]

private lemma isIsomorphicBranches_join_right {V₁ V W : Type*} {X₁ : SimpleGraph V₁}
    {G : SimpleGraph V} {H : SimpleGraph W} {ι₁ ι₂ : V₁ → W}
    (h : IsIsomorphicBranches X₁ H ι₁ ι₂) :
    IsIsomorphicBranches X₁ (G.join H) (Sum.inr ∘ ι₁) (Sum.inr ∘ ι₂) := by
  rw [isIsomorphicBranches_def] at h ⊢
  refine ⟨Sum.inr_injective.comp h.1, Sum.inr_injective.comp h.2.1,
    fun x y heq ↦ h.2.2.1 x y (Sum.inr.inj heq), fun x y ↦ by simpa using h.2.2.2.1 x y,
    fun x y ↦ by simpa using h.2.2.2.2.1 x y,
    fun x y hadj ↦ h.2.2.2.2.2.1 x y (join_adj_inr.mp hadj), ?_⟩
  rintro x (v | w) hy₁ hy₂
  · simp
  · simp only [Function.comp_apply, join_adj_inr]
    exact h.2.2.2.2.2.2 x w (fun z heq ↦ hy₁ z (congrArg Sum.inr heq))
      (fun z heq ↦ hy₂ z (congrArg Sum.inr heq))

private lemma isIsomorphicBranches_corona_fiber {V₁ V W : Type*} {X₁ : SimpleGraph V₁}
    {G : SimpleGraph V} {H : SimpleGraph W} {ι₁ ι₂ : V₁ → W}
    (h : IsIsomorphicBranches X₁ H ι₁ ι₂) (v₀ : V) :
    IsIsomorphicBranches X₁ (G.corona H)
      (fun x ↦ Sum.inr (v₀, ι₁ x)) (fun x ↦ Sum.inr (v₀, ι₂ x)) := by
  rw [isIsomorphicBranches_def] at h ⊢
  refine ⟨fun _ _ heq ↦ h.1 (Prod.mk.inj (Sum.inr.inj heq)).2,
    fun _ _ heq ↦ h.2.1 (Prod.mk.inj (Sum.inr.inj heq)).2,
    fun x y heq ↦ h.2.2.1 x y (Prod.mk.inj (Sum.inr.inj heq)).2,
    fun x y ↦ by simpa [corona_adj_inr_inr] using h.2.2.2.1 x y,
    fun x y ↦ by simpa [corona_adj_inr_inr] using h.2.2.2.2.1 x y,
    fun x y hadj ↦ h.2.2.2.2.2.1 x y (corona_adj_inr_inr.mp hadj).2, ?_⟩
  rintro x (v | ⟨v, w⟩) hy₁ hy₂
  · simp [corona_adj_inr_inl]
  · simp only [corona_adj_inr_inr]
    by_cases hv : v₀ = v
    · subst hv; refine and_congr_right fun _ ↦ h.2.2.2.2.2.2 x w ?_ ?_
      · intro z heq; exact hy₁ z (congrArg (fun t ↦ Sum.inr (v₀, t)) heq)
      · intro z heq; exact hy₂ z (congrArg (fun t ↦ Sum.inr (v₀, t)) heq)
    · simp [hv]

private lemma isIsomorphicBranches_bot_pathGraph_three :
    IsIsomorphicBranches (⊥ : SimpleGraph Unit) (pathGraph 3) (fun _ ↦ 0) (fun _ ↦ 2) := by
  rw [isIsomorphicBranches_def]
  refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ by decide,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by decide, fun _ y hy₁ hy₂ ↦ ?_⟩
  have hy1 : y = 1 := by have h0 := hy₁ (); have h2 := hy₂ (); fin_cases y <;> simp_all
  subst hy1; decide

private lemma isIsomorphicBranches_bot_cycleGraph_four :
    IsIsomorphicBranches (⊥ : SimpleGraph Unit) (cycleGraph 4) (fun _ ↦ 0) (fun _ ↦ 2) := by
  rw [isIsomorphicBranches_def]
  refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ by decide,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by decide, fun _ y hy₁ hy₂ ↦ ?_⟩
  have hy13 : y = 1 ∨ y = 3 := by have h0 := hy₁ (); have h2 := hy₂ (); fin_cases y <;> simp_all
  rcases hy13 with rfl | rfl <;> decide

private lemma hasPrettyGoodPairStateTransfer_boxProd_cycleGraph {U : Type*} [Fintype U]
    [DecidableEq U] {K : SimpleGraph U} {ι₁ ι₂ : Unit → U}
    (hbr : IsIsomorphicBranches (⊥ : SimpleGraph Unit) K ι₁ ι₂)
    {n : ℕ} [DecidableRel (K □ cycleGraph n).Adj] (hn : ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k)
    (a b : Fin n) (hb : (a.1 + n / 2) % n = b.1) :
    HasPrettyGoodPairStateTransfer (K □ cycleGraph n)
      (ι₁ (), a) (ι₂ (), a) (ι₁ (), b) (ι₂ (), b) := by
  obtain ⟨k, hk, hnk⟩ := hn
  have h4 : 4 ≤ n := hnk ▸ le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hk)
  exact (isIsomorphicBranches_boxProd_right hbr).hasPrettyGoodPairStateTransfer
    ((hasPrettyGoodStateTransfer_cycleGraph_iff (by omega) a b).mpr ⟨k, hk, hnk, hb⟩)

/-- **Pair-PGST in `P_3 □ C_n`**: when `n = 2 ^ k` (`2 ≤ k`), `P_3 □ C_n` exhibits pair-PGST
between `((0, a), (2, a))` and `((0, b), (2, b))` for antipodal `(a, b)` in `C_n`. -/
theorem hasPrettyGoodPairStateTransfer_pathGraph_three_boxProd_cycleGraph {n : ℕ}
    [DecidableRel (pathGraph 3 □ cycleGraph n).Adj]
    (hn : ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k) (a b : Fin n) (hb : (a.1 + n / 2) % n = b.1) :
    HasPrettyGoodPairStateTransfer (pathGraph 3 □ cycleGraph n) (0, a) (2, a) (0, b) (2, b) :=
  hasPrettyGoodPairStateTransfer_boxProd_cycleGraph
    isIsomorphicBranches_bot_pathGraph_three hn a b hb

/-- **Pair-PGST in `C_4 □ C_n`**: when `n = 2 ^ k` (`2 ≤ k`), `C_4 □ C_n` exhibits pair-PGST
between `((0, a), (2, a))` and `((0, b), (2, b))` for antipodal `(a, b)` in `C_n`. -/
theorem hasPrettyGoodPairStateTransfer_cycleGraph_four_boxProd_cycleGraph {n : ℕ}
    [DecidableRel (cycleGraph 4 □ cycleGraph n).Adj]
    (hn : ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k) (a b : Fin n) (hb : (a.1 + n / 2) % n = b.1) :
    HasPrettyGoodPairStateTransfer (cycleGraph 4 □ cycleGraph n) (0, a) (2, a) (0, b) (2, b) :=
  hasPrettyGoodPairStateTransfer_boxProd_cycleGraph
    isIsomorphicBranches_bot_cycleGraph_four hn a b hb

/-- **Pair-PGST in joins `G.join (cycleGraph n)`**: for any finite graph `G`, the pair-PGST
conditions of Theorem `2c9` lift to `G.join (cycleGraph n)`. -/
theorem hasPrettyGoodPairStateTransfer_join_cycleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n a : ℕ} (hn : 3 ≤ n) (ha0 : 0 < a)
    (ha2 : 2 * a < n) (ha4 : 4 * a ≠ n)
    (hn_form : (∃ k : ℕ, 2 < k ∧ n = 2 ^ k) ∨
      (∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ Odd p ∧ n = 2 ^ k * p ∧ 2 ^ (k - 2) ∣ a)) :
    HasPrettyGoodPairStateTransfer (G.join (cycleGraph n))
      (Sum.inr ⟨a, by omega⟩) (Sum.inr ⟨n - a, by omega⟩)
      (Sum.inr ⟨n / 2 - a, by omega⟩) (Sum.inr ⟨n / 2 + a, by omega⟩) := by
  obtain ⟨hm2, hn_eq, u, v, h1, h2, h3, h4, hpgst⟩ :=
    cycleGraph_dyadic_branches_pgst hn ha0 ha2 ha4 hn_form
  rw [h1, h2, h3, h4]
  exact (isIsomorphicBranches_join_right (G := G)
    (isIsomorphicBranches_cycleBranch_of_eq hm2 hn_eq)).hasPrettyGoodPairStateTransfer hpgst

/-- **Pair-PGST in coronas `G.corona (cycleGraph n)`**: for any finite graph `G` and vertex
`v₀ : V`, the pair-PGST conditions of Theorem `2c9` lift into the `v₀`-fiber of
`G.corona (cycleGraph n)`. -/
theorem hasPrettyGoodPairStateTransfer_corona_cycleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) {n a : ℕ} (hn : 3 ≤ n) (ha0 : 0 < a)
    (ha2 : 2 * a < n) (ha4 : 4 * a ≠ n)
    (hn_form : (∃ k : ℕ, 2 < k ∧ n = 2 ^ k) ∨
      (∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ Odd p ∧ n = 2 ^ k * p ∧ 2 ^ (k - 2) ∣ a)) :
    HasPrettyGoodPairStateTransfer (G.corona (cycleGraph n))
      (Sum.inr (v₀, ⟨a, by omega⟩)) (Sum.inr (v₀, ⟨n - a, by omega⟩))
      (Sum.inr (v₀, ⟨n / 2 - a, by omega⟩)) (Sum.inr (v₀, ⟨n / 2 + a, by omega⟩)) := by
  obtain ⟨hm2, hn_eq, u, v, h1, h2, h3, h4, hpgst⟩ :=
    cycleGraph_dyadic_branches_pgst hn ha0 ha2 ha4 hn_form
  rw [h1, h2, h3, h4]
  exact (isIsomorphicBranches_corona_fiber
    (isIsomorphicBranches_cycleBranch_of_eq hm2 hn_eq) v₀).hasPrettyGoodPairStateTransfer hpgst
end CycleProductFamilies

end Papers.arxiv_2402_07078
