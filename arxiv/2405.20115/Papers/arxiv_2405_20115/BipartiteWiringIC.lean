module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Pollyceno, Anubhav Chaturvedi,
   Chithra Raj, Pedro R. Dieguez, Marcin Pawłowski, "Security of device-independent quantum key
   distribution via monogamy relations from multipartite information causality",
   arXiv:2405.20115 (v1), https://arxiv.org/abs/2405.20115, DOI:
   https://doi.org/10.1103/jnng-m87v. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20115.Defs
public import Papers.arxiv_2405_20115.BipartiteNoMonogamy

import Mathlib.NumberTheory.Real.Irrational

/-!
# All-Wiring Bipartite Information Causality Across Tripartite Bipartitions

Formalizes preservation of normalization, nonnegativity, and no-signaling across deterministic
wirings (`Wiring`), all six tripartite bipartitions (`TripartiteBipartition`), and party swaps
(`swapBipartiteParties`), proves `swapAE_isotropicBox3` and quadratic invariance/degeneracy bounds,
and proves via an exact $\mathbb{Z}[\sqrt{2}]$ quadratic certificate and pentagon convex
decomposition that every deterministic wiring across every bipartition (in both RAC sender/receiver
orientations) of `isotropicBox3 α γ` on the bipartite Tsirelson pentagon satisfies
`BipartiteProtocolIC` (both Eq. (6) and repaired Eq. (7) across every $\varepsilon \in [0, 1]$).
All results use standard Lean axioms.

## Main declarations

- `isTripartiteCorr_permuteTripartite`, `isNoSignaling3_permuteTripartite`,
  `isBipartiteCorr_wiredCorrelation`, `isNoSignaling2_wiredCorrelation`,
  `isBipartiteCorr_wiredCorrelationBipartition`, `isNoSignaling2_wiredCorrelationBipartition`,
  `isBipartiteCorr_swapBipartiteParties`, `isNoSignaling2_swapBipartiteParties`, `swapAE`,
  `swapAE_isotropicBox3`, `wired_indep_x_of_f2_const`, `bipQuadFunctional_flipA`,
  `bipQuadFunctional_flipB`, `bipQuadFunctional_le_one_of_indep_x`,
  `bipQuadFunctional_le_one_of_indep_y`.
- `bipQuadFunctional_wiredCorrelationBipartition_pentagon_le_one`,
  `bipQuadFunctional_swap_wiredCorrelationBipartition_pentagon_le_one`,
  `bipartiteProtocolIC_wiredCorrelationBipartition_pentagon`,
  `bipartiteProtocolIC_swap_wiredCorrelationBipartition_pentagon`.

## Source correspondence

From `main.tex` (`arXiv:2405.20115v1`, L213–225) and
`\label{fig:wiring}`:
- `\label{eq:wiring}` and all-wiring bipartite $\mathcal{IC}$ across tripartite bipartitions:
  `isBipartiteCorr_wiredCorrelationBipartition`,
  `bipartiteProtocolIC_wiredCorrelationBipartition_pentagon`,
  `bipartiteProtocolIC_swap_wiredCorrelationBipartition_pentagon`.
-/

public section

namespace Papers.arxiv_2405_20115

open scoped BigOperators

/-! ### Correlation preservation, bipartition symmetries, and degenerate quadratic bounds -/

section WiringSymmetries

/-- Every tripartite bipartition permutation preserves `IsTripartiteCorr`. -/
theorem isTripartiteCorr_permuteTripartite {p : TripartiteCorrelation}
    (hp : IsTripartiteCorr p) (bp : TripartiteBipartition) :
    IsTripartiteCorr (permuteTripartite bp p) := by
  refine ⟨fun _ _ _ _ _ _ ↦ by cases bp <;> exact hp.1 _ _ _ _ _ _, fun x y z ↦ ?_⟩
  cases bp <;> simp only [permuteTripartite_def]
  · exact hp.2 x y z
  all_goals first
    | (have h := hp.2 x z y; simp only [Fintype.sum_bool] at h ⊢; linarith)
    | (have h := hp.2 z y x; simp only [Fintype.sum_bool] at h ⊢; linarith)
    | (have h := hp.2 y z x; simp only [Fintype.sum_bool] at h ⊢; linarith)
    | (have h := hp.2 y x z; simp only [Fintype.sum_bool] at h ⊢; linarith)
    | (have h := hp.2 z x y; simp only [Fintype.sum_bool] at h ⊢; linarith)

/-- Every tripartite bipartition permutation preserves `IsNoSignaling3`. -/
theorem isNoSignaling3_permuteTripartite {p : TripartiteCorrelation}
    (hns : IsNoSignaling3 p) (bp : TripartiteBipartition) :
    IsNoSignaling3 (permuteTripartite bp p) := by
  refine ⟨fun _ _ _ _ _ _ ↦ ?_, fun _ _ _ _ _ _ ↦ ?_, fun _ _ _ _ _ _ ↦ ?_⟩ <;>
    cases bp <;> simp only [permuteTripartite_def] <;>
    first | exact hns.1 _ _ _ _ _ _ | exact hns.2.1 _ _ _ _ _ _ | exact hns.2.2 _ _ _ _ _ _

private lemma wired_sum_b (w : Wiring) (p : TripartiteCorrelation) (x' y' a' : Bool) :
    (∑ b', wiredCorrelation w p x' y' a' b') = ∑ a, if w.f2 a = a' then
      ∑ e, ∑ b, p (w.f1 x') (w.f3 y' (w.f4 y') e) (w.f4 y') a b e else 0 := by
  simp only [wiredCorrelation_apply, Fintype.sum_bool]; cases w.f2 true <;> cases w.f2 false <;>
    cases a' <;> cases w.f5 true true <;> cases w.f5 true false <;> cases w.f5 false true <;>
    cases w.f5 false false <;> simp <;> ring

private lemma wired_sum_a (w : Wiring) (p : TripartiteCorrelation) (x' y' b' : Bool) :
    (∑ a', wiredCorrelation w p x' y' a' b') = ∑ b, ∑ e, if w.f5 b e = b' then
      ∑ a, p (w.f1 x') (w.f3 y' (w.f4 y') e) (w.f4 y') a b e else 0 := by
  simp only [wiredCorrelation_apply, Fintype.sum_bool]; cases w.f2 true <;> cases w.f2 false <;>
    cases w.f5 true true <;> cases w.f5 true false <;> cases w.f5 false true <;>
    cases w.f5 false false <;> cases b' <;> simp <;> ring

/-- A deterministic wiring maps any valid tripartite no-signaling correlation to a normalized
nonnegative bipartite correlation. -/
theorem isBipartiteCorr_wiredCorrelation {p : TripartiteCorrelation}
    (hp : IsTripartiteCorr p) (hns : IsNoSignaling3 p) (w : Wiring) :
    IsBipartiteCorr (wiredCorrelation w p) := by
  refine ⟨fun x' y' a' b' ↦ ?_, fun x' y' ↦ ?_⟩
  · rw [wiredCorrelation_apply]; exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact hp.1 _ _ _ a b e; exact le_rfl]
  · rw [show (∑ a', ∑ b', wiredCorrelation w p x' y' a' b') = ∑ e, ∑ a, ∑ b,
        p (w.f1 x') (w.f3 y' (w.f4 y') e) (w.f4 y') a b e by
      simp_rw [wired_sum_b]; simp only [Fintype.sum_bool]
      cases w.f2 true <;> cases w.f2 false <;> simp <;> ring,
      Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun a _ ↦
        hns.2.1 (w.f1 x') (w.f3 y' (w.f4 y') e) false (w.f4 y') a e,
      show (∑ e, ∑ a, ∑ b, p (w.f1 x') false (w.f4 y') a b e) =
        ∑ a, ∑ b, ∑ e, p (w.f1 x') false (w.f4 y') a b e by simp only [Fintype.sum_bool]; ring,
      hp.2]

/-- A deterministic wiring maps any tripartite no-signaling correlation to a bipartite
no-signaling correlation. -/
theorem isNoSignaling2_wiredCorrelation {p : TripartiteCorrelation} (hns : IsNoSignaling3 p)
    (w : Wiring) : IsNoSignaling2 (wiredCorrelation w p) := by
  refine ⟨fun x' y₁' y₂' a' ↦ ?_, fun x₁' x₂' y' b' ↦ ?_⟩
  · have hA : ∀ y', (∑ b', wiredCorrelation w p x' y' a' b') =
        ∑ a, if w.f2 a = a' then ∑ b, ∑ e, p (w.f1 x') false false a b e else 0 := fun y' ↦ by
      rw [wired_sum_b]; refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs
      · rw [Finset.sum_congr rfl fun e _ ↦
          hns.2.1 (w.f1 x') (w.f3 y' (w.f4 y') e) false (w.f4 y') a e, Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ hns.1 (w.f1 x') false (w.f4 y') false a b
      · rfl
    rw [hA y₁', hA y₂']
  · have hB : ∀ x', (∑ a', wiredCorrelation w p x' y' a' b') = ∑ b, ∑ e, if w.f5 b e = b' then
        ∑ a, p false (w.f3 y' (w.f4 y') e) (w.f4 y') a b e else 0 := fun x' ↦ by
      rw [wired_sum_a]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> [exact hns.2.2 (w.f1 x') false (w.f3 y' (w.f4 y') e) (w.f4 y') b e; rfl]
    rw [hB x₁', hB x₂']

/-- Any deterministic wiring across any bipartition of a valid no-signaling tripartite correlation
is a normalized nonnegative bipartite correlation. -/
theorem isBipartiteCorr_wiredCorrelationBipartition {p : TripartiteCorrelation}
    (hp : IsTripartiteCorr p) (hns : IsNoSignaling3 p) (bp : TripartiteBipartition)
    (w : Wiring) : IsBipartiteCorr (wiredCorrelationBipartition bp w p) :=
  isBipartiteCorr_wiredCorrelation (isTripartiteCorr_permuteTripartite hp bp)
    (isNoSignaling3_permuteTripartite hns bp) w

/-- Any deterministic wiring across any bipartition of a tripartite no-signaling correlation is
bipartite no-signaling. -/
theorem isNoSignaling2_wiredCorrelationBipartition {p : TripartiteCorrelation}
    (hns : IsNoSignaling3 p) (bp : TripartiteBipartition) (w : Wiring) :
    IsNoSignaling2 (wiredCorrelationBipartition bp w p) :=
  isNoSignaling2_wiredCorrelation (isNoSignaling3_permuteTripartite hns bp) w

/-- Party-swap preserves `IsBipartiteCorr`. -/
theorem isBipartiteCorr_swapBipartiteParties {q : BinaryBipartiteCorr}
    (hq : IsBipartiteCorr q) : IsBipartiteCorr (swapBipartiteParties q) :=
  ⟨fun x y a b ↦ hq.1 y x b a, fun x y ↦ by
    simp only [swapBipartiteParties_apply]; rw [Finset.sum_comm]; exact hq.2 y x⟩

/-- Party-swap preserves `IsNoSignaling2`. -/
theorem isNoSignaling2_swapBipartiteParties {q : BinaryBipartiteCorr}
    (hns : IsNoSignaling2 q) : IsNoSignaling2 (swapBipartiteParties q) :=
  ⟨fun x y₁ y₂ a ↦ hns.2 y₁ y₂ x a, fun x₁ x₂ y b ↦ hns.1 y x₁ x₂ b⟩

/-- Bipartition involution exchanging parties $\mathcal{A}$ and $\mathcal{E}$. -/
@[expose] def swapAE : TripartiteBipartition → TripartiteBipartition
  | .A_BE => .E_BA | .A_EB => .E_AB | .E_BA => .A_BE
  | .E_AB => .A_EB | .B_AE => .B_EA | .B_EA => .B_AE

/-- Exchanging $\alpha$ and $\gamma$ in `isotropicBox3` matches applying `swapAE` to the
tripartite bipartition. -/
theorem swapAE_isotropicBox3 (bp : TripartiteBipartition) (α γ : ℝ) :
    permuteTripartite bp (isotropicBox3 γ α) =
      permuteTripartite (swapAE bp) (isotropicBox3 α γ) := by
  ext u1 u2 u3 o1 o2 o3
  cases bp <;> simp [swapAE, permuteTripartite_def, isotropicBox3_apply] <;> ring

/-- Invariance of `bipQuadFunctional` under flipping Alice's output bit $a \mapsto \neg a$. -/
theorem bipQuadFunctional_flipA (q : BinaryBipartiteCorr) :
    bipQuadFunctional (fun x y a b ↦ q x y (!a) b) = bipQuadFunctional q := by
  have hS : ∀ y b, bipS (fun x y a b ↦ q x y (!a) b) y b = -bipS q y b :=
    fun _ _ ↦ by simp [bipS_apply, bipD_apply]; ring
  have hM : ∀ y b, bipM (fun x y a b ↦ q x y (!a) b) y b = -bipM q y b :=
    fun _ _ ↦ by simp [bipM_apply, bipD_apply]; ring
  rw [bipQuadFunctional_def, bipQuadFunctional_def]
  simp_rw [show ∀ y b, bipPB (fun x y a b ↦ q x y (!a) b) y b = bipPB q y b from
    fun _ _ ↦ by simp [bipPB_apply, add_comm], hS, hM, quadTerm_neg_right,
    ← sub_eq_add_neg, sub_neg_eq_add, Fintype.sum_bool]; ring

/-- Invariance of `bipQuadFunctional` under flipping Bob's output bit $b \mapsto \neg b$. -/
theorem bipQuadFunctional_flipB (q : BinaryBipartiteCorr) :
    bipQuadFunctional (fun x y a b ↦ q x y a (!b)) = bipQuadFunctional q := by
  rw [bipQuadFunctional_def, bipQuadFunctional_def]
  simp only [Fintype.sum_bool, bipPB_apply, bipS_apply, bipM_apply, bipD_apply,
    Bool.not_false, Bool.not_true]; ring

private lemma quadTerm_le_self {w s : ℝ} (hw : 0 ≤ w) (hs : |s| ≤ w) : quadTerm w s ≤ w := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos; · simp
  rw [quadTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hw_pos.ne'), div_le_iff₀ hw_pos]
  have hsq : s ^ 2 ≤ w ^ 2 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
  nlinarith

private lemma bipQuadFunctional_le_one_of_M_zero {q : BinaryBipartiteCorr}
    (hq : IsBipartiteCorr q) (hns : IsNoSignaling2 q) (hM : ∀ b1, bipM q true b1 = 0) :
    bipQuadFunctional q ≤ 1 := by
  have hsum_pb : (∑ b0 : Bool, bipPB q false b0) = 1 := by
    have hn := hq.2 false false; simp only [Fintype.sum_bool, bipPB_apply] at hn ⊢; linarith
  rw [bipQuadFunctional_def]
  simp only [hM, quadTerm_zero_right, add_zero, Finset.sum_const_zero, mul_zero]
  refine (Finset.sum_le_sum fun b0 _ ↦ quadTerm_le_self
    (add_nonneg (hq.1 false false false b0) (hq.1 false false true b0)) (by
      have hsm := bipS_M_abs_le_bipPB hq hns false b0; rw [bipPB_apply] at hsm
      linarith [abs_nonneg (bipM q false b0)])).trans_eq hsum_pb

/-- Any valid no-signaling bipartite correlation independent of Alice's input $x$ satisfies
`bipQuadFunctional q ≤ 1`. -/
theorem bipQuadFunctional_le_one_of_indep_x {q : BinaryBipartiteCorr}
    (hq : IsBipartiteCorr q) (hns : IsNoSignaling2 q)
    (hind : ∀ x y a b, q x y a b = q false y a b) : bipQuadFunctional q ≤ 1 :=
  bipQuadFunctional_le_one_of_M_zero hq hns fun b1 ↦ by
    simp only [bipM_apply, bipD_apply, hind true true _ b1]; ring

private lemma quadTerm_pair_le_weight {w s m : ℝ} (hw : 0 ≤ w) (hsm : |s| + |m| ≤ w) :
    quadTerm w s + (1 / 2 : ℝ) * (quadTerm (w + s) m + quadTerm (w - s) m) ≤ w := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · simp [abs_nonpos_iff.mp (by linarith [abs_nonneg m] : |s| ≤ 0),
      abs_nonpos_iff.mp (by linarith [abs_nonneg s] : |m| ≤ 0)]
  rcases eq_or_ne m 0 with rfl | hm_ne
  · simpa [quadTerm_zero_right] using quadTerm_le_self hw_pos.le (by simpa using hsm)
  have hwp : 0 < w + s := by linarith [neg_le_abs s, abs_pos.mpr hm_ne]
  have hwm : 0 < w - s := by linarith [le_abs_self s, abs_pos.mpr hm_ne]
  have h1ms : 0 < w - |s| := by linarith [abs_pos.mpr hm_ne]
  have h1ps : 0 < w + |s| := by linarith [abs_nonneg s]
  have hm_sq : m ^ 2 ≤ (w - |s|) ^ 2 := by
    rw [← sq_abs m]; exact sq_le_sq' (by linarith [abs_nonneg m]) (by linarith)
  rw [quadTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hw_pos.ne'),
    quadTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hwp.ne'),
    quadTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hwm.ne'),
    show s ^ 2 / w + 1 / 2 * (m ^ 2 / (w + s) + m ^ 2 / (w - s)) =
      s ^ 2 / w + m ^ 2 * w / ((w - |s|) * (w + |s|)) by
      have hws : w ^ 2 - s ^ 2 = (w - |s|) * (w + |s|) := by rw [← sq_abs s]; ring
      have hne : w ^ 2 - s ^ 2 ≠ 0 := by nlinarith [mul_pos hwp hwm]
      rw [← hws]; field_simp [hw_pos.ne', hwp.ne', hwm.ne', hne]; ring]
  have hdiv : m ^ 2 * w / ((w - |s|) * (w + |s|)) ≤ w * (w - |s|) / (w + |s|) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm_sq hw_pos.le)
      (mul_pos h1ms h1ps).le).trans_eq (by field_simp [h1ms.ne', h1ps.ne'])
  have hnn : 0 ≤ |s| * (w - |s|) * (|s| + 2 * w) / (w * (w + |s|)) :=
    div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg s) h1ms.le) (by linarith [abs_nonneg s]))
      (mul_pos hw_pos h1ps).le
  linarith [show w - (s ^ 2 / w + w * (w - |s|) / (w + |s|)) =
    |s| * (w - |s|) * (|s| + 2 * w) / (w * (w + |s|)) by
    rw [← sq_abs s]; field_simp [hw_pos.ne', h1ps.ne']; ring]

/-- Any valid no-signaling bipartite correlation independent of Bob's input $y$ satisfies
`bipQuadFunctional q ≤ 1`. -/
theorem bipQuadFunctional_le_one_of_indep_y {q : BinaryBipartiteCorr}
    (hq : IsBipartiteCorr q) (hns : IsNoSignaling2 q)
    (hind : ∀ x y₁ y₂ a b, q x y₁ a b = q x y₂ a b) : bipQuadFunctional q ≤ 1 := by
  have hsum_pb : (∑ b : Bool, bipPB q true b) = 1 := by
    have hn := hq.2 false true; simp only [Fintype.sum_bool, bipPB_apply] at hn ⊢; linarith
  rw [bipQuadFunctional_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun b _ ↦ ?_).trans_eq hsum_pb
  rw [show bipPB q false b = bipPB q true b by simp only [bipPB_apply, hind _ false true],
    show bipS q false b = bipS q true b by simp only [bipS_apply, bipD_apply, hind _ false true]]
  exact quadTerm_pair_le_weight (add_nonneg (hq.1 false true false b) (hq.1 false true true b))
    (bipS_M_abs_le_bipPB hq hns true b)

/-- When a wiring post-processes Alice's output via a constant map `w.f2`, the resulting wired
correlation is independent of Alice's new input `x'`. -/
theorem wired_indep_x_of_f2_const {p : TripartiteCorrelation} (hns : IsNoSignaling3 p)
    {w : Wiring} (hconst : w.f2 false = w.f2 true) (x' y' a' b' : Bool) :
    wiredCorrelation w p x' y' a' b' = wiredCorrelation w p false y' a' b' := by
  have hns2 := (isNoSignaling2_wiredCorrelation hns w).2 x' false y' b'; set c := w.f2 false
  have hz : ∀ x0, wiredCorrelation w p x0 y' (!c) b' = 0 := fun x0 ↦ by
    rw [wiredCorrelation_apply]; refine Finset.sum_eq_zero fun a _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    have hne : w.f2 a ≠ !c := by cases a <;> cases h : w.f2 false <;> simp [c, h, ← hconst]
    simp [hne]
  simp only [Fintype.sum_bool] at hns2
  cases ha : a' <;> cases hc : c <;> simp only [hc, Bool.not_false, Bool.not_true] at hz ⊢ <;>
    first | rw [hz x', hz false] | linarith [hz x', hz false]

private lemma bipQuadFunctional_swap_wired_f2_const {p : TripartiteCorrelation}
    (hp : IsTripartiteCorr p) (hns : IsNoSignaling3 p) {w : Wiring}
    (hconst : w.f2 false = w.f2 true) :
    bipQuadFunctional (swapBipartiteParties (wiredCorrelation w p)) ≤ 1 :=
  bipQuadFunctional_le_one_of_indep_y
    (isBipartiteCorr_swapBipartiteParties (isBipartiteCorr_wiredCorrelation hp hns w))
    (isNoSignaling2_swapBipartiteParties (isNoSignaling2_wiredCorrelation hns w))
    fun x y₁ y₂ a b ↦ by simp only [swapBipartiteParties_apply]; rw [wired_indep_x_of_f2_const hns
      hconst y₁ x b a, wired_indep_x_of_f2_const hns hconst y₂ x b a]

end WiringSymmetries

/-! ### Exact $\mathbb{Z}[\sqrt{2}]$ quadratic certificate and pentagon convex hull -/

section PentagonCertificate

private abbrev ZN := Nat × Nat
private abbrev Q2 := ZN × ZN
private abbrev Q2F := Q2 × Nat
private abbrev SlEntry := (Q2 × Q2 × Q2) × (Q2 × Q2 × Q2)
private abbrev HcEntry := (Q2 × Q2 × Q2 × Q2) × (Q2 × Q2 × Q2 × Q2)
private def znNorm (x : ZN) : ZN := if Nat.ble x.2 x.1 then (x.1 - x.2, 0) else (0, x.2 - x.1)
private def znAdd (x y : ZN) : ZN := (x.1 + y.1, x.2 + y.2)
private def znSub (x y : ZN) : ZN := (x.1 + y.2, x.2 + y.1)
private def znNeg (x : ZN) : ZN := (x.2, x.1)
private def znMul (x y : ZN) : ZN := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def znLe (x y : ZN) : Bool := Nat.ble (x.1 + y.2) (x.2 + y.1)
private def znZero (x : ZN) : Bool := Nat.beq x.1 x.2
private def q2Add (x y : Q2) : Q2 := (znAdd x.1 y.1, znAdd x.2 y.2)
private def q2Sub (x y : Q2) : Q2 := (znSub x.1 y.1, znSub x.2 y.2)
private def q2Neg (x : Q2) : Q2 := (znNeg x.1, znNeg x.2)
private def q2Mul (x y : Q2) : Q2 :=
  (znAdd (znMul x.1 y.1) (let p := znMul x.2 y.2; (2 * p.1, 2 * p.2)),
   znAdd (znMul x.1 y.2) (znMul x.2 y.1))
private def q2Conj (x : Q2) : Q2 := (x.1, znNeg x.2)
private def q2Norm (x : Q2) : ZN :=
  let aa := znMul x.1 x.1; let bb := znMul x.2 x.2; znSub aa (2 * bb.1, 2 * bb.2)
private def q2Can (z : Q2) : Q2 := (znNorm z.1, znNorm z.2)
private def q2fAdd (f g : Q2F) : Q2F :=
  if znZero f.1.1 && znZero f.1.2 then g else if znZero g.1.1 && znZero g.1.2 then f
  else if Nat.beq f.2 g.2 then (q2Add f.1 g.1, f.2)
  else ((znNorm (f.1.1.1 * g.2 + g.1.1.1 * f.2, f.1.1.2 * g.2 + g.1.1.2 * f.2),
      znNorm (f.1.2.1 * g.2 + g.1.2.1 * f.2, f.1.2.2 * g.2 + g.1.2.2 * f.2)), f.2 * g.2)
private def q2fQuad (W U : Q2) : Q2F :=
  if (znZero U.1 && znZero U.2) || (znZero W.1 && znZero W.2) then (((0, 0), (0, 0)), 1)
  else let n := q2Norm W; let num := q2Mul (q2Mul U U) (q2Conj W)
    if znLe (0, 0) n then (q2Can num, 32 * (n.1 - n.2)) else (q2Can (q2Neg num), 32 * (n.2 - n.1))
private def q2fHalf (f : Q2F) : Q2F :=
  if znZero f.1.1 && znZero f.1.2 then (((0, 0), (0, 0)), 1) else (f.1, 2 * f.2)
private def q2fLeOne (f : Q2F) : Bool :=
  let R : ZN := znSub (f.2, 0) f.1.1; let B : ZN := f.1.2
  let r2 := znMul R R; let b2 := znMul B B; let twoB2 : ZN := (2 * b2.1, 2 * b2.2)
  if znLe (0, 0) R then if znLe B (0, 0) then true else znLe twoB2 r2
  else if znLe B (0, 0) && !znZero B then znLe r2 twoB2 else false
private def checkSlPair (s0 s1 : SlEntry) : Bool :=
  let a0 := q2fQuad s0.1.1 s0.1.2.1; let a1 := q2fQuad s0.2.1 s0.2.2.1
  let b0 := q2fHalf (q2fAdd (q2fQuad (q2Add s1.1.1 s1.1.2.1) s1.1.2.2)
    (q2fQuad (q2Sub s1.1.1 s1.1.2.1) s1.1.2.2))
  let b1 := q2fHalf (q2fAdd (q2fQuad (q2Add s1.2.1 s1.2.2.1) s1.2.2.2)
    (q2fQuad (q2Sub s1.2.1 s1.2.2.1) s1.2.2.2))
  q2fLeOne (q2fAdd (q2fAdd a0 a1) (q2fAdd b0 b1))
private def swPairSlice (p q : Q2 × Q2 × Q2 × Q2) : SlEntry :=
  let mk (p0 p1 q0 q1 : Q2) : Q2 × Q2 × Q2 :=
    let w := q2Add p0 p1; let d0 := q2Sub p0 p1; let d1 := q2Sub q0 q1
    (((2 * w.1.1, 2 * w.1.2), (2 * w.2.1, 2 * w.2.2)), q2Add d0 d1, q2Sub d0 d1)
  (mk p.1 p.2.1 q.1 q.2.1, mk p.2.2.1 p.2.2.2 q.2.2.1 q.2.2.2)
private noncomputable def znEval (x : ZN) : ℝ := (x.1 : ℝ) - (x.2 : ℝ)
private noncomputable def q2Eval (x : Q2) : ℝ := znEval x.1 + znEval x.2 * Real.sqrt 2
private noncomputable def q2fEval (f : Q2F) : ℝ := q2Eval f.1 / (f.2 : ℝ)
private lemma znEval_norm (x : ZN) : znEval (znNorm x) = znEval x := by
  dsimp only [znNorm, znEval]; split_ifs with h
  · rw [Nat.cast_sub (Nat.ble_eq.mp h)]; ring
  · rw [Nat.cast_sub (Nat.le_of_not_le (fun hle ↦ h (Nat.ble_eq.mpr hle)))]; ring
private lemma znEval_add (x y : ZN) : znEval (znAdd x y) = znEval x + znEval y := by
  simp [znEval, znAdd]; ring
private lemma znEval_sub (x y : ZN) : znEval (znSub x y) = znEval x - znEval y := by
  simp [znEval, znSub]; ring
private lemma znEval_neg (x : ZN) : znEval (znNeg x) = -znEval x := by simp [znEval, znNeg]
private lemma znEval_mul (x y : ZN) : znEval (znMul x y) = znEval x * znEval y := by
  simp [znEval, znMul]; ring
private lemma znEval_scale2 (x : ZN) : znEval (2 * x.1, 2 * x.2) = 2 * znEval x := by
  simp [znEval]; ring
private lemma znLe_iff (x y : ZN) : znLe x y = true ↔ znEval x ≤ znEval y := by
  simp only [znLe, Nat.ble_eq, znEval]
  exact ⟨fun h ↦ by have hc : (x.1 : ℝ) + y.2 ≤ x.2 + y.1 := by { exact_mod_cast h }; linarith,
    fun h ↦ by exact_mod_cast (show (x.1 : ℝ) + y.2 ≤ x.2 + y.1 by linarith)⟩
private lemma znZero_iff (x : ZN) : znZero x = true ↔ znEval x = 0 := by
  simp only [znZero, Nat.beq_eq, znEval]
  exact ⟨fun h ↦ by rw [h]; ring, fun h ↦ by exact_mod_cast (by linarith : (x.1 : ℝ) = x.2)⟩
private lemma q2Eval_add (x y : Q2) : q2Eval (q2Add x y) = q2Eval x + q2Eval y := by
  simp only [q2Eval, q2Add, znEval_add]; ring
private lemma q2Eval_sub (x y : Q2) : q2Eval (q2Sub x y) = q2Eval x - q2Eval y := by
  simp only [q2Eval, q2Sub, znEval_sub]; ring
private lemma q2Eval_neg (x : Q2) : q2Eval (q2Neg x) = -q2Eval x := by
  simp only [q2Eval, q2Neg, znEval_neg]; ring
private lemma q2Eval_can (x : Q2) : q2Eval (q2Can x) = q2Eval x := by
  simp only [q2Eval, q2Can, znEval_norm]
private lemma q2Eval_scale2 (z : Q2) :
    q2Eval ((2 * z.1.1, 2 * z.1.2), (2 * z.2.1, 2 * z.2.2)) = 2 * q2Eval z := by
  simp [q2Eval, znEval]; ring
private lemma q2Eval_mul (x y : Q2) : q2Eval (q2Mul x y) = q2Eval x * q2Eval y := by
  simp only [q2Eval, q2Mul, znEval_add, znEval_mul, znEval_scale2]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); ring_nf; simp [hsq]
private lemma q2Eval_mul_conj (x : Q2) : q2Eval x * q2Eval (q2Conj x) = znEval (q2Norm x) := by
  simp only [q2Eval, q2Conj, q2Norm, znEval_neg, znEval_sub, znEval_mul, znEval_scale2]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); ring_nf; simp [hsq]
private lemma q2Eval_eq_zero_iff (x : Q2) :
    q2Eval x = 0 ↔ znZero x.1 = true ∧ znZero x.2 = true := by
  rw [znZero_iff, znZero_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by simp only [q2Eval, h1, h2, zero_mul, add_zero]⟩
  by_cases h2 : znEval x.2 = 0
  · exact ⟨by dsimp only [q2Eval] at h; rw [h2, zero_mul, add_zero] at h; exact h, h2⟩
  · exfalso; have h2r : (x.2.1 : ℝ) - (x.2.2 : ℝ) ≠ 0 := h2
    have hrat : Real.sqrt 2 = ↑(-((x.1.1 : ℤ) - (x.1.2 : ℤ)) : ℚ) /
        ↑((x.2.1 : ℤ) - (x.2.2 : ℤ) : ℚ) := by
      dsimp only [q2Eval, znEval] at h; push_cast; field_simp [h2r]; linarith
    rw [← Rat.cast_div] at hrat; exact irrational_sqrt_two.ne_rat _ hrat
private lemma q2fEval_add {f g : Q2F} (hf : 0 < f.2) (hg : 0 < g.2) :
    q2fEval (q2fAdd f g) = q2fEval f + q2fEval g ∧ 0 < (q2fAdd f g).2 := by
  dsimp only [q2fAdd]; split_ifs with hfz hgz hden
  · exact ⟨by simp [q2fEval, (q2Eval_eq_zero_iff f.1).mpr (Bool.and_eq_true _ _ |>.mp hfz)], hg⟩
  · exact ⟨by simp [q2fEval, (q2Eval_eq_zero_iff g.1).mpr (Bool.and_eq_true _ _ |>.mp hgz)], hf⟩
  · exact ⟨by simp only [q2fEval, q2Eval_add, Nat.beq_eq.mp hden]; ring, hf⟩
  · refine ⟨?_, Nat.mul_pos hf hg⟩; simp only [q2fEval, q2Eval]
    rw [znEval_norm, znEval_norm]; simp only [znEval]
    push_cast; field_simp [Nat.cast_ne_zero.mpr hf.ne', Nat.cast_ne_zero.mpr hg.ne']; ring
private lemma q2fEval_half {f : Q2F} (hf : 0 < f.2) :
    q2fEval (q2fHalf f) = (1 / 2 : ℝ) * q2fEval f ∧ 0 < (q2fHalf f).2 := by
  dsimp only [q2fHalf]; split_ifs with hfz
  · have hf0 := (q2Eval_eq_zero_iff f.1).mpr (Bool.and_eq_true _ _ |>.mp hfz)
    refine ⟨?_, Nat.one_pos⟩
    dsimp only [q2fEval]
    rw [hf0, zero_div, mul_zero]
    simp [q2Eval, znEval]
  · exact ⟨by simp only [q2fEval]; push_cast; ring, by omega⟩
private lemma q2Conj_ne_zero {W : Q2} (hW : q2Eval W ≠ 0) : q2Eval (q2Conj W) ≠ 0 := by
  intro h; have hc := (q2Eval_eq_zero_iff (q2Conj W)).mp h; apply hW; rw [q2Eval_eq_zero_iff]
  have hn : znEval (znNeg W.2) = 0 := (znZero_iff _).mp hc.2
  rw [znEval_neg, neg_eq_zero] at hn; exact ⟨hc.1, (znZero_iff _).mpr hn⟩
private lemma q2fEval_quad_nz {W U : Q2} (hW : q2Eval W ≠ 0) {n1 n2 : Nat} {snum : Q2}
    {snum_sgn : ℝ} (h12 : n2 < n1)
    (hsub : (n1 : ℝ) - n2 = snum_sgn * (q2Eval W * q2Eval (q2Conj W)))
    (hs : q2Eval snum = snum_sgn * (q2Eval U * q2Eval U * q2Eval (q2Conj W)))
    (hsgn : snum_sgn = 1 ∨ snum_sgn = -1) :
    q2fEval (q2Can snum, 32 * (n1 - n2)) = quadTerm (q2Eval W / 32) (q2Eval U / 32) ∧
      0 < 32 * (n1 - n2) := by
  refine ⟨?_, by omega⟩
  rw [q2fEval, q2Eval_can, hs, Nat.cast_mul, Nat.cast_sub h12.le, Nat.cast_ofNat, hsub,
    quadTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (div_ne_zero hW (by norm_num)))]
  have hC := q2Conj_ne_zero hW; rcases hsgn with rfl | rfl <;> field_simp [hW, hC]
private lemma q2fEval_quad (W U : Q2) :
    q2fEval (q2fQuad W U) = quadTerm (q2Eval W / 32) (q2Eval U / 32) ∧ 0 < (q2fQuad W U).2 := by
  dsimp only [q2fQuad]; split_ifs with hz hpos
  · refine ⟨?_, Nat.one_pos⟩; rcases Bool.or_eq_true _ _ |>.mp hz with hUz | hWz
    · rw [(q2Eval_eq_zero_iff U).mpr (Bool.and_eq_true _ _ |>.mp hUz),
        zero_div, quadTerm_zero_right]; simp [q2fEval, q2Eval, znEval]
    · rw [(q2Eval_eq_zero_iff W).mpr (Bool.and_eq_true _ _ |>.mp hWz),
        zero_div, quadTerm_zero_left]; simp [q2fEval, q2Eval, znEval]
  · simp only [Bool.or_eq_true, Bool.and_eq_true, not_or, not_and] at hz
    have hW : q2Eval W ≠ 0 := fun h ↦ let hq := (q2Eval_eq_zero_iff W).mp h; hz.2 hq.1 hq.2
    have hn_pos : 0 < znEval (q2Norm W) := lt_of_le_of_ne
      (by simpa [znEval] using (znLe_iff (0, 0) (q2Norm W)).mp hpos)
      (Ne.symm (by rw [← q2Eval_mul_conj]; exact mul_ne_zero hW (q2Conj_ne_zero hW)))
    have hgt : (q2Norm W).2 < (q2Norm W).1 := by
      dsimp only [znEval] at hn_pos
      exact_mod_cast (by linarith : ((q2Norm W).2 : ℝ) < (q2Norm W).1)
    exact q2fEval_quad_nz hW hgt
      (by have := q2Eval_mul_conj W; dsimp only [znEval] at this; linarith)
      (by simp only [q2Eval_mul]; ring) (Or.inl rfl)
  · simp only [Bool.or_eq_true, Bool.and_eq_true, not_or, not_and] at hz
    have hW : q2Eval W ≠ 0 := fun h ↦ let hq := (q2Eval_eq_zero_iff W).mp h; hz.2 hq.1 hq.2
    have hn_lt : znEval (q2Norm W) < 0 := by
      by_contra hge
      exact hpos ((znLe_iff (0, 0) (q2Norm W)).mpr (by simpa [znEval] using not_lt.mp hge))
    have hlt : (q2Norm W).1 < (q2Norm W).2 := by
      dsimp only [znEval] at hn_lt; exact_mod_cast (by linarith : ((q2Norm W).1 : ℝ) < (q2Norm W).2)
    exact q2fEval_quad_nz hW hlt
      (by have := q2Eval_mul_conj W; dsimp only [znEval] at this; linarith)
      (by simp only [q2Eval_neg, q2Eval_mul]; ring) (Or.inr rfl)
private lemma q2fLeOne_sound {f : Q2F} (hf : 0 < f.2) (hok : q2fLeOne f = true) :
    q2fEval f ≤ 1 := by
  rw [q2fEval, div_le_one (Nat.cast_pos.mpr hf), q2Eval]
  set R : ZN := znSub (f.2, 0) f.1.1; set B : ZN := f.1.2
  have hR : znEval R = (f.2 : ℝ) - znEval f.1.1 := by rw [znEval_sub]; simp [znEval]
  suffices h : znEval B * Real.sqrt 2 ≤ znEval R by linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2b2 : znEval (2 * (znMul B B).1, 2 * (znMul B B).2) = 2 * znEval B ^ 2 := by
    simp only [znEval]; push_cast; have hm := znEval_mul B B; dsimp only [znEval] at hm; nlinarith
  have hr2 : znEval (znMul R R) = znEval R ^ 2 := by rw [znEval_mul]; ring
  dsimp only [q2fLeOne] at hok; change (if znLe (0, 0) R then _ else _) = true at hok
  split_ifs at hok with hRnn hBnp hBnp2
  · exact (mul_nonpos_of_nonpos_of_nonneg (by simpa [znEval] using (znLe_iff B (0, 0)).mp hBnp)
      (Real.sqrt_nonneg 2)).trans (by simpa [znEval] using (znLe_iff (0, 0) R).mp hRnn)
  · have hR0 : 0 ≤ znEval R := by simpa [znEval] using (znLe_iff (0, 0) R).mp hRnn
    have hB0 : 0 ≤ znEval B := le_of_not_ge fun hle ↦
      hBnp ((znLe_iff B (0, 0)).mpr (by simpa [znEval] using hle))
    have hle_sq := (znLe_iff _ _).mp hok; rw [h2b2, hr2] at hle_sq
    have hab := Real.sqrt_le_sqrt (show (znEval B * Real.sqrt 2) ^ 2 ≤ znEval R ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (mul_nonneg hB0 (Real.sqrt_nonneg 2)), Real.sqrt_sq hR0] at hab
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hBnp2
    have hR_neg : znEval R < 0 := by
      by_contra hge
      exact hRnn ((znLe_iff (0, 0) R).mpr (by simpa [znEval] using not_lt.mp hge))
    have hB0 : znEval B ≤ 0 := by simpa [znEval] using (znLe_iff B (0, 0)).mp hBnp2.1
    have hle_sq := (znLe_iff _ _).mp hok; rw [h2b2, hr2] at hle_sq
    have hab := Real.sqrt_le_sqrt
      (show (-znEval R) ^ 2 ≤ ((-znEval B) * Real.sqrt 2) ^ 2 by nlinarith)
    rw [Real.sqrt_sq (by linarith),
      Real.sqrt_sq (mul_nonneg (by linarith) (Real.sqrt_nonneg 2))] at hab; linarith
private lemma q2fEval_quadPair (W S M : Q2) :
    let s := q2fAdd (q2fQuad (q2Add W S) M) (q2fQuad (q2Sub W S) M)
    q2fEval (q2fHalf s) = (1 / 2 : ℝ) * (quadTerm ((q2Eval W + q2Eval S) / 32) (q2Eval M / 32) +
      quadTerm ((q2Eval W - q2Eval S) / 32) (q2Eval M / 32)) ∧ 0 < (q2fHalf s).2 := by
  obtain ⟨hp, hpp⟩ := q2fEval_quad (q2Add W S) M; obtain ⟨hm, hmp⟩ := q2fEval_quad (q2Sub W S) M
  obtain ⟨hs, hsp⟩ := q2fEval_add hpp hmp; obtain ⟨hh, hhp⟩ := q2fEval_half hsp
  exact ⟨by rw [hh, hs, hp, hm, q2Eval_add, q2Eval_sub], hhp⟩
private lemma checkSlPair_sound {s0 s1 : SlEntry} (hok : checkSlPair s0 s1 = true) :
    (quadTerm (q2Eval s0.1.1 / 32) (q2Eval s0.1.2.1 / 32) +
      quadTerm (q2Eval s0.2.1 / 32) (q2Eval s0.2.2.1 / 32)) +
      (1 / 2 : ℝ) *
        ((quadTerm ((q2Eval s1.1.1 + q2Eval s1.1.2.1) / 32) (q2Eval s1.1.2.2 / 32) +
          quadTerm ((q2Eval s1.1.1 - q2Eval s1.1.2.1) / 32) (q2Eval s1.1.2.2 / 32)) +
         (quadTerm ((q2Eval s1.2.1 + q2Eval s1.2.2.1) / 32) (q2Eval s1.2.2.2 / 32) +
          quadTerm ((q2Eval s1.2.1 - q2Eval s1.2.2.1) / 32) (q2Eval s1.2.2.2 / 32))) ≤ 1 := by
  dsimp only [checkSlPair] at hok
  obtain ⟨ha0, ha0p⟩ := q2fEval_quad s0.1.1 s0.1.2.1
  obtain ⟨ha1, ha1p⟩ := q2fEval_quad s0.2.1 s0.2.2.1
  obtain ⟨hb0, hb0p⟩ := q2fEval_quadPair s1.1.1 s1.1.2.1 s1.1.2.2
  obtain ⟨hb1, hb1p⟩ := q2fEval_quadPair s1.2.1 s1.2.2.1 s1.2.2.2
  obtain ⟨hs0, hs0p⟩ := q2fEval_add ha0p ha1p; obtain ⟨hb, hbp⟩ := q2fEval_add hb0p hb1p
  obtain ⟨htot, htotp⟩ := q2fEval_add hs0p hbp
  have hle := q2fLeOne_sound htotp hok; rw [htot, hs0, hb, ha0, ha1, hb0, hb1] at hle; linarith
private def iso16 (v x y z a b e : Bool) : Q2 :=
  let ab := xor a b == (x && y); let eb := xor e b == (z && y)
  if !v then ((2, 0), if ab then (1, 0) else (0, 1))
  else ((if eb then 4 else 0, 0), (if ab then 2 else 0, if eb then 2 else 0))
private def permIso16 (v : Bool) (bp : Nat) (u1 u2 u3 o1 o2 o3 : Bool) : Q2 :=
  match bp with
  | 0 => iso16 v u1 u2 u3 o1 o2 o3 | 1 => iso16 v u1 u3 u2 o1 o3 o2
  | 2 => iso16 v u3 u2 u1 o3 o2 o1 | 3 => iso16 v u2 u3 u1 o2 o3 o1
  | 4 => iso16 v u2 u1 u3 o2 o1 o3 | _ => iso16 v u3 u1 u2 o3 o1 o2
private def sum4Box (v : Bool) (bp : Nat) (b01 b10 b11 z g0 g1 target u a0 : Bool) : Q2 :=
  let f5 (b e : Bool) := if b then (if e then b11 else b10) else (if e then b01 else false)
  let sb (b e : Bool) :=
    if f5 b e == target then permIso16 v bp u (if e then g1 else g0) z a0 b e else ((0, 0), (0, 0))
  q2Add (q2Add (sb false false) (sb false true)) (q2Add (sb true false) (sb true true))
private def mkUnSlice (v : Bool) (bp : Nat) (b01 b10 b11 z g0 g1 : Bool) : SlEntry :=
  let mk (bp2 : Bool) : Q2 × Q2 × Q2 :=
    let qy x a := sum4Box v bp b01 b10 b11 z g0 g1 bp2 x a
    let w := q2Add (qy false false) (qy false true)
    let d0 := q2Sub (qy false false) (qy false true); let d1 := q2Sub (qy true false) (qy true true)
    (q2Can ((2 * w.1.1, 2 * w.1.2), (2 * w.2.1, 2 * w.2.2)), q2Can (q2Add d0 d1),
      q2Can (q2Sub d0 d1))
  (mk false, mk true)
private def mkSwHc (v : Bool) (bp : Nat) (b01 b10 b11 z g0 g1 : Bool) : HcEntry :=
  let qsw y0 a bp2 := q2Can (sum4Box v bp b01 b10 b11 z g0 g1 a y0 bp2)
  ((qsw false false false, qsw false true false, qsw false false true, qsw false true true),
   (qsw true false false, qsw true true false, qsw true false true, qsw true true true))
private def bool3 : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]
private def listDedup {α : Type} [BEq α] : List α → List α
  | [] => [] | a :: l => if l.any (a == ·) then listDedup l else a :: listDedup l
private lemma mem_listDedup {α : Type} [BEq α]
    (heq : ∀ x y : α, (x == y) = true → x = y) {x : α} {l : List α} (hx : x ∈ l) :
    x ∈ listDedup l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    dsimp only [listDedup]; rcases List.mem_cons.mp hx with rfl | hxl
    · split_ifs with h
      · obtain ⟨y, hyl, hy⟩ := List.any_eq_true.mp h; rw [← heq x y hy] at hyl; exact ih hyl
      · exact List.mem_cons_self
    · split_ifs <;> [exact ih hxl; exact List.mem_cons_of_mem a (ih hxl)]
private lemma beq_prod_sound {α β : Type} [BEq α] [BEq β]
    (ha : ∀ x y : α, (x == y) = true → x = y) (hb : ∀ x y : β, (x == y) = true → x = y) :
    ∀ x y : α × β, (x == y) = true → x = y
  | (_, _), (_, _), h => let h' := Bool.and_eq_true _ _ |>.mp h
    Prod.ext (ha _ _ h'.1) (hb _ _ h'.2)
private lemma q2_beq_sound : ∀ x y : Q2, (x == y) = true → x = y :=
  let zn := beq_prod_sound (fun _ _ ↦ Nat.eq_of_beq_eq_true) (fun _ _ ↦ Nat.eq_of_beq_eq_true)
  beq_prod_sound zn zn
private lemma sl_beq_sound : ∀ x y : SlEntry, (x == y) = true → x = y :=
  let t := beq_prod_sound q2_beq_sound (beq_prod_sound q2_beq_sound q2_beq_sound)
  beq_prod_sound t t
private lemma hc_beq_sound : ∀ x y : HcEntry, (x == y) = true → x = y :=
  let q := beq_prod_sound q2_beq_sound
    (beq_prod_sound q2_beq_sound (beq_prod_sound q2_beq_sound q2_beq_sound))
  beq_prod_sound q q
private def swPair4 (h0 h1 : HcEntry) : Bool :=
  checkSlPair (swPairSlice h0.1 h1.1) (swPairSlice h0.2 h1.2) &&
  checkSlPair (swPairSlice h0.2 h1.2) (swPairSlice h0.1 h1.1) &&
  checkSlPair (swPairSlice h0.1 h1.1) (swPairSlice h0.1 h1.1) &&
  checkSlPair (swPairSlice h0.2 h1.2) (swPairSlice h0.2 h1.2)
private def checkUnBp (v : Bool) (bp : Nat) : Bool :=
  bool3.all fun f ↦
    let xs := listDedup (bool3.map fun t ↦ mkUnSlice v bp f.1 f.2.1 f.2.2 t.1 t.2.1 t.2.2)
    xs.all fun s0 ↦ xs.all fun s1 ↦ checkSlPair s0 s1
private def checkSwBp (v : Bool) (bp : Nat) : Bool :=
  bool3.all fun f ↦
    let xs := listDedup (bool3.map fun t ↦ mkSwHc v bp f.1 f.2.1 f.2.2 t.1 t.2.1 t.2.2)
    xs.all fun h0 ↦ xs.all fun h1 ↦ swPair4 h0 h1
private lemma un_all :
    (List.range 6).all (fun bp ↦ checkUnBp false bp && checkUnBp true bp) = true := by decide
private lemma sw_ok_f : [0, 1, 2, 3, 4, 5].all (checkSwBp false) = true := by decide
private lemma sw_ok_t0 : checkSwBp true 0 = true := by decide
private lemma sw_ok_t1 : checkSwBp true 1 = true := by decide
private lemma sw_ok_t2 : checkSwBp true 2 = true := by decide
private lemma sw_ok_t3 : checkSwBp true 3 = true := by decide
private lemma sw_ok_t4 : checkSwBp true 4 = true := by decide
private lemma sw_ok_t5 : checkSwBp true 5 = true := by decide
private lemma mem_bool3 (a b c : Bool) : (a, b, c) ∈ bool3 := by
  cases a <;> cases b <;> cases c <;> decide
private lemma checkUnBp_ok (v : Bool) (bp : Nat) (hbp : bp < 6) : checkUnBp v bp = true := by
  have h := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp un_all bp (List.mem_range.mpr hbp))
  cases v <;> [exact h.1; exact h.2]
private lemma checkSwBp_ok (v : Bool) (bp : Nat) (hbp : bp < 6) : checkSwBp v bp = true := by
  cases v
  · rcases (show bp = 0 ∨ bp = 1 ∨ bp = 2 ∨ bp = 3 ∨ bp = 4 ∨ bp = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> exact List.all_eq_true.mp sw_ok_f _ (by decide)
  · match bp, hbp with
    | 0, _ => exact sw_ok_t0 | 1, _ => exact sw_ok_t1 | 2, _ => exact sw_ok_t2
    | 3, _ => exact sw_ok_t3 | 4, _ => exact sw_ok_t4 | 5, _ => exact sw_ok_t5
private lemma all_bool3_dedup_pair {α : Type} [BEq α] (heq : ∀ x y : α, (x == y) = true → x = y)
    (P : α → α → Bool) (f : Bool × Bool × Bool → α)
    (h : (listDedup (bool3.map f)).all (fun x ↦ (listDedup (bool3.map f)).all (P x)) = true)
    (a0 b0 c0 a1 b1 c1 : Bool) : P (f (a0, b0, c0)) (f (a1, b1, c1)) = true := by
  have hm : ∀ a b c, f (a, b, c) ∈ listDedup (bool3.map f) := fun a b c ↦
    mem_listDedup heq (List.mem_map_of_mem (mem_bool3 a b c))
  exact List.all_eq_true.mp (List.all_eq_true.mp h _ (hm a0 b0 c0)) _ (hm a1 b1 c1)
private lemma checkUnBp_mem (v : Bool) {bp : Nat} (hbp : bp < 6)
    (b01 b10 b11 z0 g00 g01 z1 g10 g11 : Bool) :
    checkSlPair (mkUnSlice v bp b01 b10 b11 z0 g00 g01)
      (mkUnSlice v bp b01 b10 b11 z1 g10 g11) = true :=
  all_bool3_dedup_pair sl_beq_sound checkSlPair
    (fun t ↦ mkUnSlice v bp b01 b10 b11 t.1 t.2.1 t.2.2)
    (List.all_eq_true.mp (checkUnBp_ok v bp hbp) (b01, b10, b11) (mem_bool3 b01 b10 b11))
    z0 g00 g01 z1 g10 g11
private lemma checkSwBp_mem (v : Bool) {bp : Nat} (hbp : bp < 6)
    (b01 b10 b11 z0 g00 g01 z1 g10 g11 f0 f1 : Bool) :
    let h0 := mkSwHc v bp b01 b10 b11 z0 g00 g01
    let h1 := mkSwHc v bp b01 b10 b11 z1 g10 g11
    checkSlPair (swPairSlice (if f0 then h0.2 else h0.1) (if f0 then h1.2 else h1.1))
      (swPairSlice (if f1 then h0.2 else h0.1) (if f1 then h1.2 else h1.1)) = true := by
  have hp := all_bool3_dedup_pair hc_beq_sound swPair4
    (fun t ↦ mkSwHc v bp b01 b10 b11 t.1 t.2.1 t.2.2)
    (List.all_eq_true.mp (checkSwBp_ok v bp hbp) (b01, b10, b11) (mem_bool3 b01 b10 b11))
    z0 g00 g01 z1 g10 g11
  simp only [swPair4, Bool.and_eq_true] at hp
  cases f0 <;> cases f1 <;> [exact hp.1.2; exact hp.1.1.1; exact hp.1.1.2; exact hp.2]
private noncomputable def isoVertex (v : Bool) : TripartiteCorrelation :=
  if !v then isotropicBox3 (1 / Real.sqrt 2) 0
  else isotropicBox3 (1 / Real.sqrt 2) (1 - 1 / Real.sqrt 2)
private lemma wiredCorrelation_relabel (bp : TripartiteBipartition) (w : Wiring)
    (p : TripartiteCorrelation) (sx sy sa sb : Bool) :
    (fun x' y' a' b' ↦
      wiredCorrelationBipartition bp w p (xor x' sx) (xor y' sy) (xor a' sa) (xor b' sb)) =
      wiredCorrelationBipartition bp
        { f1 := fun x' ↦ w.f1 (xor x' sx), f2 := fun a ↦ xor (w.f2 a) sa,
          f3 := fun y' z e ↦ w.f3 (xor y' sy) z e, f4 := fun y' ↦ w.f4 (xor y' sy),
          f5 := fun b e ↦ xor (w.f5 b e) sb } p := by
  ext x' y' a' b'; simp only [wiredCorrelationBipartition_def, wiredCorrelation_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun e _ ↦ if_congr ?_ rfl rfl
  cases w.f2 a <;> cases w.f5 b e <;> cases a' <;> cases b' <;> cases sa <;> cases sb <;> decide

private lemma isoVertex_valid (v : Bool) :
    IsTripartiteCorr (isoVertex v) ∧ IsNoSignaling3 (isoVertex v) := by
  have h1s : 1 / Real.sqrt 2 ≤ 1 := (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr
    (by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])
  refine ⟨?_, by cases v <;> exact isNoSignaling3_isotropicBox3 _ _⟩
  cases v <;> dsimp only [isoVertex]
  · exact isTripartiteCorr_isotropicBox3 (by positivity) le_rfl (by linarith)
  · exact isTripartiteCorr_isotropicBox3 (by positivity) (sub_nonneg.mpr h1s) (by linarith)
private def bpToNat : TripartiteBipartition → Nat
  | .A_BE => 0 | .A_EB => 1 | .E_BA => 2 | .E_AB => 3 | .B_AE => 4 | .B_EA => 5
private lemma bpToNat_lt (bp : TripartiteBipartition) : bpToNat bp < 6 := by cases bp <;> decide
private lemma iso16_eval (v x y z a b e : Bool) :
    q2Eval (iso16 v x y z a b e) / 16 = isoVertex v x y z a b e := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have h0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [inv_eq_one_div, div_eq_div_iff h0 (by norm_num)]; linarith
  cases v <;> by_cases hab : xor a b = (x && y) <;> by_cases heb : xor e b = (z && y) <;>
    simp [iso16, isoVertex, q2Eval, znEval, isotropicBox3_apply, hab, heb, hinv] <;> ring
private lemma permIso16_eval (v : Bool) (bp : TripartiteBipartition) (u1 u2 u3 o1 o2 o3 : Bool) :
    q2Eval (permIso16 v (bpToNat bp) u1 u2 u3 o1 o2 o3) / 16 =
      permuteTripartite bp (isoVertex v) u1 u2 u3 o1 o2 o3 := by
  cases bp <;> simp only [bpToNat, permIso16, permuteTripartite_def, iso16_eval]
private lemma sum4Box_eval (v : Bool) (bp : TripartiteBipartition)
    (b01 b10 b11 z g0 g1 target u a0 : Bool) :
    let f5 (b e : Bool) := if b then (if e then b11 else b10) else (if e then b01 else false)
    q2Eval (sum4Box v (bpToNat bp) b01 b10 b11 z g0 g1 target u a0) / 16 =
      ∑ b : Bool, ∑ e : Bool, if f5 b e = target then
        permuteTripartite bp (isoVertex v) u (if e then g1 else g0) z a0 b e else 0 := by
  intro f5
  have hs : ∀ b e : Bool, q2Eval (if f5 b e == target then
      permIso16 v (bpToNat bp) u (if e then g1 else g0) z a0 b e else ((0, 0), (0, 0))) / 16 =
      if f5 b e = target then permuteTripartite bp (isoVertex v) u (if e then g1 else g0) z a0 b e
      else 0 := fun b e ↦ by
    by_cases h : f5 b e = target
    · simp only [h, beq_self_eq_true, ↓reduceIte, permIso16_eval]
    · simp only [h, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, q2Eval, znEval]; norm_num
  have hb : ∀ g : Bool → Bool → ℝ,
      (∑ b : Bool, ∑ e : Bool, g b e) =
        g false false + g false true + (g true false + g true true) :=
    fun g ↦ by simp only [Fintype.sum_bool]; ring
  rw [hb]
  dsimp only [sum4Box]
  rw [q2Eval_add, q2Eval_add, q2Eval_add, add_div, add_div, add_div,
    hs false false, hs false true, hs true false, hs true true]
private def normW (w : Wiring) : Wiring :=
  { f1 := w.f1, f2 := fun a ↦ xor (w.f2 a) (w.f2 false), f3 := w.f3, f4 := w.f4,
    f5 := fun b e ↦ xor (w.f5 b e) (w.f5 false false) }
private lemma wired_bipartition_flip_norm (bp : TripartiteBipartition) (p : TripartiteCorrelation)
    (w : Wiring) (hf2c : w.f2 false ≠ w.f2 true) :
    (∀ a, (normW w).f2 a = a) ∧ (normW w).f5 false false = false ∧
      bipQuadFunctional (wiredCorrelationBipartition bp (normW w) p) =
        bipQuadFunctional (wiredCorrelationBipartition bp w p) ∧
      bipQuadFunctional (swapBipartiteParties (wiredCorrelationBipartition bp (normW w) p)) =
        bipQuadFunctional (swapBipartiteParties (wiredCorrelationBipartition bp w p)) := by
  have hflip : wiredCorrelationBipartition bp (normW w) p = fun x y a b ↦
      wiredCorrelationBipartition bp w p x y (xor a (w.f2 false)) (xor b (w.f5 false false)) := by
    have hrel := (wiredCorrelation_relabel bp w p false false (w.f2 false) (w.f5 false false)).symm
    simp only [Bool.xor_false] at hrel
    exact hrel
  have hf2_id : ∀ a, (normW w).f2 a = a := fun a ↦ by
    dsimp only [normW]; cases h0 : w.f2 false <;> cases h1 : w.f2 true
    · exact absurd (h0.trans h1.symm) hf2c
    · cases a <;> simp [h0, h1]
    · cases a <;> simp [h0, h1]
    · exact absurd (h0.trans h1.symm) hf2c
  refine ⟨hf2_id, by simp [normW], ?_, ?_⟩
  · rw [hflip]; cases w.f2 false <;> cases w.f5 false false <;>
      simp only [Bool.xor_false, Bool.xor_true, bipQuadFunctional_flipA, bipQuadFunctional_flipB]
  · rw [show swapBipartiteParties (wiredCorrelationBipartition bp (normW w) p) = fun x y a b ↦
        swapBipartiteParties (wiredCorrelationBipartition bp w p)
          x y (xor a (w.f5 false false)) (xor b (w.f2 false)) by ext; simp [hflip]]
    cases w.f5 false false <;> cases w.f2 false <;>
      simp only [Bool.xor_false, Bool.xor_true, bipQuadFunctional_flipA, bipQuadFunctional_flipB]
private lemma quadTerm_div32_neg_iff {a b c d : ℝ} (h : d = c ∨ d = -c) :
    quadTerm (a / 32 + b / 32) d = quadTerm ((a + b) / 32) c ∧
      quadTerm (a / 32 - b / 32) d = quadTerm ((a - b) / 32) c := by
  rw [show a / 32 + b / 32 = (a + b) / 32 by ring, show a / 32 - b / 32 = (a - b) / 32 by ring]
  rcases h with rfl | rfl <;> simp [quadTerm_neg_right]
private lemma wired_vertex_eval (v : Bool) (bp : TripartiteBipartition) {w : Wiring}
    (hf2 : ∀ a, w.f2 a = a) (hf5_0 : w.f5 false false = false) (u_y u_x target a0 : Bool) :
    wiredCorrelationBipartition bp w (isoVertex v) u_x u_y a0 target =
      q2Eval (sum4Box v (bpToNat bp) (w.f5 false true) (w.f5 true false) (w.f5 true true)
        (w.f4 u_y) (w.f3 u_y (w.f4 u_y) false) (w.f3 u_y (w.f4 u_y) true)
        target (w.f1 u_x) a0) / 16 := by
  rw [sum4Box_eval]; simp only [wiredCorrelationBipartition_def, wiredCorrelation_apply]
  have hf5_eq : ∀ b e, w.f5 b e = if b then (if e then w.f5 true true else w.f5 true false)
      else (if e then w.f5 false true else false) :=
    fun b e ↦ by cases b <;> cases e <;> simp [hf5_0]
  rw [show (∑ a : Bool, ∑ b : Bool, ∑ e : Bool,
      if w.f2 a = a0 ∧ w.f5 b e = target then permuteTripartite bp (isoVertex v) (w.f1 u_x)
        (w.f3 u_y (w.f4 u_y) e) (w.f4 u_y) a b e else 0) =
      ∑ b : Bool, ∑ e : Bool, ∑ a : Bool,
        if w.f2 a = a0 ∧ w.f5 b e = target then permuteTripartite bp (isoVertex v) (w.f1 u_x)
          (w.f3 u_y (w.f4 u_y) e) (w.f4 u_y) a b e else 0 by simp only [Fintype.sum_bool]; ring]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  rw [hf5_eq b e, Fintype.sum_bool, hf2 true, hf2 false,
    show w.f3 u_y (w.f4 u_y) e = if e then w.f3 u_y (w.f4 u_y) true
      else w.f3 u_y (w.f4 u_y) false by cases e <;> rfl]
  by_cases hfb : (if b then if e then w.f5 true true else w.f5 true false
      else if e then w.f5 false true else false) = target <;>
    cases a0 <;> simp only [hfb, ↓reduceIte, and_true, and_false, Bool.false_eq_true,
      Bool.true_eq_false, add_zero, zero_add]
private lemma bipQuadFunctional_wired_vertex_le_one (v : Bool) (bp : TripartiteBipartition)
    (w : Wiring) : bipQuadFunctional (wiredCorrelationBipartition bp w (isoVertex v)) ≤ 1 := by
  obtain ⟨hp, hns⟩ := isoVertex_valid v
  have hpp := isTripartiteCorr_permuteTripartite hp bp
  have hnsp := isNoSignaling3_permuteTripartite hns bp
  by_cases hf2c : w.f2 false = w.f2 true
  · exact bipQuadFunctional_le_one_of_indep_x (isBipartiteCorr_wiredCorrelation hpp hnsp w)
      (isNoSignaling2_wiredCorrelation hnsp w)
      fun x _ _ _ ↦ wired_indep_x_of_f2_const hnsp hf2c x _ _ _
  obtain ⟨hf2_id, hf5_zero, hinv, _⟩ := wired_bipartition_flip_norm bp (isoVertex v) w hf2c
  rw [← hinv]; set w' := normW w; by_cases hf1c : w'.f1 false = w'.f1 true
  · exact bipQuadFunctional_le_one_of_indep_x (isBipartiteCorr_wiredCorrelation hpp hnsp w')
      (isNoSignaling2_wiredCorrelation hnsp w') fun x _ _ _ ↦ by
        simp only [wiredCorrelationBipartition_def, wiredCorrelation_apply]; cases x <;> simp [hf1c]
  let b01 := w'.f5 false true; let b10 := w'.f5 true false; let b11 := w'.f5 true true
  let z0 := w'.f4 false; let g00 := w'.f3 false z0 false; let g01 := w'.f3 false z0 true
  let z1 := w'.f4 true; let g10 := w'.f3 true z1 false; let g11 := w'.f3 true z1 true
  have hbd := checkSlPair_sound
    (checkUnBp_mem v (bpToNat_lt bp) b01 b10 b11 z0 g00 g01 z1 g10 g11)
  have hns2 := isNoSignaling2_wiredCorrelationBipartition hns bp w'
  let q := wiredCorrelationBipartition bp w' (isoVertex v)
  have hsl : ∀ (y' b0 : Bool),
      let sl := mkUnSlice v (bpToNat bp) b01 b10 b11 (w'.f4 y')
        (w'.f3 y' (w'.f4 y') false) (w'.f3 y' (w'.f4 y') true)
      let half := if b0 then sl.2 else sl.1
      bipPB q y' b0 = q2Eval half.1 / 32 ∧ bipS q y' b0 = q2Eval half.2.1 / 32 ∧
      (bipM q y' b0 = q2Eval half.2.2 / 32 ∨ bipM q y' b0 = -(q2Eval half.2.2 / 32)) := by
    intro y' b0 sl half
    let qy := sum4Box v (bpToNat bp) b01 b10 b11 (w'.f4 y')
      (w'.f3 y' (w'.f4 y') false) (w'.f3 y' (w'.f4 y') true) b0
    have h1e : q2Eval half.1 = 2 * (q2Eval (qy false false) + q2Eval (qy false true)) ∧
        q2Eval half.2.1 = (q2Eval (qy false false) - q2Eval (qy false true)) +
          (q2Eval (qy true false) - q2Eval (qy true true)) ∧
        q2Eval half.2.2 = (q2Eval (qy false false) - q2Eval (qy false true)) -
          (q2Eval (qy true false) - q2Eval (qy true true)) := by
      dsimp only [half, sl, mkUnSlice, qy]
      cases b0 <;> simp [q2Eval_can, q2Eval_add, q2Eval_sub, q2Eval_scale2]
    have hev : ∀ x a, q x y' a b0 = q2Eval (qy (w'.f1 x) a) / 16 :=
      fun x a ↦ wired_vertex_eval v bp hf2_id hf5_zero y' x b0 a
    have hpb_t := bipPB_eq_of_isNoSignaling2 hns2 true y' b0
    refine ⟨?_, ?_⟩
    · rw [bipPB_apply, h1e.1]; cases hf10 : w'.f1 false
      · rw [hev false false, hev false true, hf10]; ring
      · have hf11 : w'.f1 true = false := by
          cases h : w'.f1 true
          · rfl
          · exact absurd (hf10.trans h.symm) hf1c
        rw [bipPB_apply] at hpb_t
        rw [show q false y' false b0 + q false y' true b0 =
            q true y' false b0 + q true y' true b0 by exact hpb_t.symm,
          hev true false, hev true true, hf11]; ring
    · cases hf10 : w'.f1 false <;> cases hf11 : w'.f1 true
      · exact absurd (hf10.trans hf11.symm) hf1c
      · refine ⟨?_, Or.inl ?_⟩ <;> (simp only [bipS_apply, bipM_apply, bipD_apply,
          hev false false, hev false true, hev true false, hev true true,
          hf10, hf11, h1e.2.1, h1e.2.2]; ring)
      · refine ⟨?_, Or.inr ?_⟩ <;> (simp only [bipS_apply, bipM_apply, bipD_apply,
          hev false false, hev false true, hev true false, hev true true,
          hf10, hf11, h1e.2.1, h1e.2.2]; ring)
      · exact absurd (hf10.trans hf11.symm) hf1c
  have h0f := hsl false false; have h0t := hsl false true
  have h1f := hsl true false; have h1t := hsl true true
  simp only [Bool.false_eq_true, ↓reduceIte] at h0f h0t h1f h1t
  change bipQuadFunctional q ≤ 1
  rw [bipQuadFunctional_def, Fintype.sum_bool, Fintype.sum_bool,
    h0t.1, h0f.1, h0t.2.1, h0f.2.1, h1t.1, h1f.1, h1t.2.1, h1f.2.1]
  rw [(quadTerm_div32_neg_iff h1f.2.2).1, (quadTerm_div32_neg_iff h1f.2.2).2,
    (quadTerm_div32_neg_iff h1t.2.2).1, (quadTerm_div32_neg_iff h1t.2.2).2]; linarith
private lemma bipQuadFunctional_swap_wired_vertex_le_one (v : Bool) (bp : TripartiteBipartition)
    (w : Wiring) :
    bipQuadFunctional
      (swapBipartiteParties (wiredCorrelationBipartition bp w (isoVertex v))) ≤ 1 := by
  obtain ⟨hp, hns⟩ := isoVertex_valid v
  have hpp := isTripartiteCorr_permuteTripartite hp bp
  have hnsp := isNoSignaling3_permuteTripartite hns bp
  by_cases hf2c : w.f2 false = w.f2 true
  · exact bipQuadFunctional_swap_wired_f2_const hpp hnsp hf2c
  obtain ⟨hf2_id, hf5_zero, _, hinv⟩ := wired_bipartition_flip_norm bp (isoVertex v) w hf2c
  rw [← hinv]; set w' := normW w
  let b01 := w'.f5 false true; let b10 := w'.f5 true false; let b11 := w'.f5 true true
  let z0 := w'.f4 false; let g00 := w'.f3 false z0 false; let g01 := w'.f3 false z0 true
  let z1 := w'.f4 true; let g10 := w'.f3 true z1 false; let g11 := w'.f3 true z1 true
  let h0 := mkSwHc v (bpToNat bp) b01 b10 b11 z0 g00 g01
  let h1 := mkSwHc v (bpToNat bp) b01 b10 b11 z1 g10 g11
  let q := swapBipartiteParties (wiredCorrelationBipartition bp w' (isoVertex v))
  have hev : ∀ x' y' a' b', q x' y' a' b' = q2Eval (
      let h := mkSwHc v (bpToNat bp) b01 b10 b11 (w'.f4 x')
        (w'.f3 x' (w'.f4 x') false) (w'.f3 x' (w'.f4 x') true)
      let row := if w'.f1 y' then h.2 else h.1
      if b' then (if a' then row.2.2.2 else row.2.2.1)
      else (if a' then row.2.1 else row.1)) / 16 := fun x' y' a' b' ↦ by
    dsimp only [q, swapBipartiteParties_apply]; rw [wired_vertex_eval v bp hf2_id hf5_zero]
    dsimp only [mkSwHc, b01, b10, b11]; cases w'.f1 y' <;> cases a' <;> cases b' <;>
      exact congrArg (· / 16) (q2Eval_can _).symm
  have hrow : ∀ y' : Bool,
      let sl := swPairSlice (if w'.f1 y' then h0.2 else h0.1) (if w'.f1 y' then h1.2 else h1.1)
      bipPB q y' false = q2Eval sl.1.1 / 32 ∧ bipS q y' false = q2Eval sl.1.2.1 / 32 ∧
      bipM q y' false = q2Eval sl.1.2.2 / 32 ∧ bipPB q y' true = q2Eval sl.2.1 / 32 ∧
      bipS q y' true = q2Eval sl.2.2.1 / 32 ∧ bipM q y' true = q2Eval sl.2.2.2 / 32 := fun y' ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [swPairSlice, bipPB_apply, bipS_apply, bipM_apply, bipD_apply, hev,
        Bool.false_eq_true, ↓reduceIte, q2Eval_scale2, q2Eval_add, q2Eval_sub]; ring)
  have hbd := checkSlPair_sound (checkSwBp_mem v (bpToNat_lt bp)
    b01 b10 b11 z0 g00 g01 z1 g10 g11 (w'.f1 false) (w'.f1 true))
  have r0 := hrow false; have r1 := hrow true; dsimp only at r0 r1
  change bipQuadFunctional q ≤ 1
  rw [bipQuadFunctional_def, Fintype.sum_bool, Fintype.sum_bool, r0.2.2.2.1, r0.1, r0.2.2.2.2.1,
    r0.2.1, r1.2.2.2.1, r1.1, r1.2.2.2.2.1, r1.2.1, r1.2.2.2.2.2, r1.2.2.1]
  simp_rw [← add_div, ← sub_div]; linarith
private lemma pentagon_half_weights {a g : ℝ} (hg0 : 0 ≤ g) (hga : g ≤ a)
    (ha : a ≤ 1 / Real.sqrt 2) (hsum : a + g ≤ 1) :
    ∃ (t0 t1 t2 t4 : ℝ), 0 ≤ t0 ∧ 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t4 ∧ t0 + t1 + t2 + t4 = 1 ∧
      (t1 + t2) * (1 / Real.sqrt 2) + t4 * (1 - 1 / Real.sqrt 2) = a ∧
      t2 * (1 - 1 / Real.sqrt 2) + t4 * (1 / Real.sqrt 2) = g := by
  set s2 := Real.sqrt 2; have hs2 : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv : 1 / s2 = s2 / 2 := by rw [div_eq_div_iff hs2.ne' (by norm_num)]; linarith
  by_cases hlin : g ≤ (s2 - 1) * a
  · refine ⟨1 - s2 * a, s2 * a - (s2 + 2) * g, (s2 + 2) * g, 0,
      by rw [le_div_iff₀ hs2] at ha; linarith, ?_, by positivity, le_rfl, by ring,
      by rw [hinv]; nlinarith [hsq], by rw [hinv]; nlinarith [hsq]⟩
    rw [show s2 * a - (s2 + 2) * g = s2 * (a - (s2 + 1) * g) by nlinarith [hsq]]
    exact mul_nonneg hs2.le (by nlinarith)
  · push Not at hlin
    refine ⟨1 - (a + g), 0, ((s2 + 2) * a - s2 * g) / 2, ((s2 + 2) * g - s2 * a) / 2,
      by linarith, le_rfl, by nlinarith, ?_, by ring,
      by rw [hinv]; nlinarith [hsq], by rw [hinv]; nlinarith [hsq]⟩
    linarith [mul_nonneg hs2.le (show 0 ≤ (s2 + 1) * g - a by nlinarith [hsq]),
      show (s2 + 2) * g - s2 * a = s2 * ((s2 + 1) * g - a) by nlinarith [hsq]]
private lemma isotropicBox3_pentagon_convex {α γ : ℝ} (hα0 : 0 ≤ α) (hγ0 : 0 ≤ γ)
    (hα : α ≤ 1 / Real.sqrt 2) (hγ : γ ≤ 1 / Real.sqrt 2) (hsum : α + γ ≤ 1) :
    ∃ (t0 t1 t2 t3 t4 : ℝ), 0 ≤ t0 ∧ 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 ∧
      t0 + t1 + t2 + t3 + t4 = 1 ∧
      isotropicBox3 α γ = fun x y z a b e ↦
        t0 * isotropicBox3 0 0 x y z a b e + t1 * isotropicBox3 (1 / Real.sqrt 2) 0 x y z a b e +
        t2 * isotropicBox3 (1 / Real.sqrt 2) (1 - 1 / Real.sqrt 2) x y z a b e +
        t3 * isotropicBox3 0 (1 / Real.sqrt 2) x y z a b e +
        t4 * isotropicBox3 (1 - 1 / Real.sqrt 2) (1 / Real.sqrt 2) x y z a b e := by
  have hcomb : ∀ t0 t1 t2 t3 t4 : ℝ, t0 + t1 + t2 + t3 + t4 = 1 →
      (t1 + t2) * (1 / Real.sqrt 2) + t4 * (1 - 1 / Real.sqrt 2) = α →
      t2 * (1 - 1 / Real.sqrt 2) + (t3 + t4) * (1 / Real.sqrt 2) = γ →
      isotropicBox3 α γ = fun x y z a b e ↦
        t0 * isotropicBox3 0 0 x y z a b e + t1 * isotropicBox3 (1 / Real.sqrt 2) 0 x y z a b e +
        t2 * isotropicBox3 (1 / Real.sqrt 2) (1 - 1 / Real.sqrt 2) x y z a b e +
        t3 * isotropicBox3 0 (1 / Real.sqrt 2) x y z a b e +
        t4 * isotropicBox3 (1 - 1 / Real.sqrt 2) (1 / Real.sqrt 2) x y z a b e := by
    intro t0 t1 t2 t3 t4 hts hta htg; ext x y z a b e; simp only [isotropicBox3_apply]
    rw [show 1 - α - γ = t0 * (1 - 0 - 0) + t1 * (1 - 1 / Real.sqrt 2 - 0) +
        t2 * (1 - 1 / Real.sqrt 2 - (1 - 1 / Real.sqrt 2)) + t3 * (1 - 0 - 1 / Real.sqrt 2) +
        t4 * (1 - (1 - 1 / Real.sqrt 2) - 1 / Real.sqrt 2) by linarith, ← hta, ← htg]; ring
  rcases le_total γ α with hga | hag
  · obtain ⟨t0, t1, t2, t4, h0, h1, h2, h4, hs, ha, hg⟩ := pentagon_half_weights hγ0 hga hα hsum
    exact ⟨t0, t1, t2, 0, t4, h0, h1, h2, le_rfl, h4, by linarith,
      hcomb _ _ _ _ _ (by linarith) ha (by linarith)⟩
  · obtain ⟨t0, t3, t4, t2, h0, h3, h4, h2, hs, hg, ha⟩ :=
      pentagon_half_weights hα0 hag hγ (by linarith)
    exact ⟨t0, 0, t2, t3, t4, h0, le_rfl, h2, h3, h4, by linarith,
      hcomb _ _ _ _ _ (by linarith) (by linarith) (by linarith)⟩
private lemma wired_convex5 (bp : TripartiteBipartition) (w : Wiring)
    (t : Fin 5 → ℝ) (p : Fin 5 → TripartiteCorrelation) (x' y' a' b' : Bool) :
    wiredCorrelationBipartition bp w (fun x y z a b e ↦ ∑ i : Fin 5, t i * p i x y z a b e)
        x' y' a' b' =
      ∑ i : Fin 5, t i * wiredCorrelationBipartition bp w (p i) x' y' a' b' := by
  simp only [wiredCorrelationBipartition_def, wiredCorrelation_apply]
  have hperm : ∀ x y z a b e,
      permuteTripartite bp (fun x y z a b e ↦ ∑ j : Fin 5, t j * p j x y z a b e) x y z a b e =
        ∑ j : Fin 5, t j * permuteTripartite bp (p j) x y z a b e := fun _ _ _ _ _ _ ↦ by
    cases bp <;> rfl
  have hite : ∀ a b e, (if w.f2 a = a' ∧ w.f5 b e = b' then ∑ j : Fin 5, t j *
        permuteTripartite bp (p j) (w.f1 x') (w.f3 y' (w.f4 y') e) (w.f4 y') a b e else 0) =
      ∑ j : Fin 5, t j * (if w.f2 a = a' ∧ w.f5 b e = b' then
        permuteTripartite bp (p j) (w.f1 x') (w.f3 y' (w.f4 y') e) (w.f4 y') a b e else 0) :=
    fun a b e ↦ by split_ifs <;> simp
  simp_rw [hperm, hite, Fintype.sum_bool, Fin.sum_univ_five]; ring
private def orientCorr (swap : Bool) (q : BinaryBipartiteCorr) : BinaryBipartiteCorr :=
  if swap then swapBipartiteParties q else q
private lemma pentagon_quad_aux (bp : TripartiteBipartition) (w : Wiring) (swap : Bool)
    {α γ : ℝ} (hα0 : 0 ≤ α) (hγ0 : 0 ≤ γ) (hα : α ≤ 1 / Real.sqrt 2)
    (hγ : γ ≤ 1 / Real.sqrt 2) (hsum : α + γ ≤ 1) :
    bipQuadFunctional (orientCorr swap (wiredCorrelationBipartition bp w (isotropicBox3 α γ))) ≤
      1 := by
  obtain ⟨t0, t1, t2, t3, t4, ht0, ht1, ht2, ht3, ht4, hts, hbox⟩ :=
    isotropicBox3_pentagon_convex hα0 hγ0 hα hγ hsum
  let ts : Fin 5 → ℝ := ![t0, t1, t2, t3, t4]
  let ps : Fin 5 → TripartiteCorrelation := ![isotropicBox3 0 0, isoVertex false, isoVertex true,
    isotropicBox3 0 (1 / Real.sqrt 2), isotropicBox3 (1 - 1 / Real.sqrt 2) (1 / Real.sqrt 2)]
  have hts0 : ∀ i : Fin 5, 0 ≤ ts i := fun i ↦ by fin_cases i <;> assumption
  have hts1 : ∑ i : Fin 5, ts i = 1 := by simp only [Fin.sum_univ_five, ts]; exact hts
  have hps_v : ∀ i : Fin 5, IsTripartiteCorr (ps i) ∧ IsNoSignaling3 (ps i) := fun i ↦ by
    have h1s : 1 / Real.sqrt 2 ≤ 1 := (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr
      (by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])
    fin_cases i
    · exact ⟨isTripartiteCorr_isotropicBox3 le_rfl le_rfl (by norm_num),
        isNoSignaling3_isotropicBox3 0 0⟩
    · exact isoVertex_valid false
    · exact isoVertex_valid true
    · exact ⟨isTripartiteCorr_isotropicBox3 le_rfl (by positivity) (by linarith),
        isNoSignaling3_isotropicBox3 _ _⟩
    · exact ⟨isTripartiteCorr_isotropicBox3 (sub_nonneg.mpr h1s) (by positivity) (by linarith),
        isNoSignaling3_isotropicBox3 _ _⟩
  let qs : Fin 5 → BinaryBipartiteCorr := fun i ↦
    orientCorr swap (wiredCorrelationBipartition bp w (ps i))
  have hq_exp : orientCorr swap (wiredCorrelationBipartition bp w (isotropicBox3 α γ)) =
      fun x y a b ↦ ∑ i : Fin 5, ts i * qs i x y a b := by
    have hbx : isotropicBox3 α γ = fun x y z a b e ↦ ∑ i : Fin 5, ts i * ps i x y z a b e := by
      ext xx yy zz aa bb ee; rw [hbox, Fin.sum_univ_five]; rfl
    ext x y a b; dsimp only [orientCorr, qs]; cases swap <;> simp [hbx, wired_convex5]
  have hqs_val : ∀ i ∈ (Finset.univ : Finset (Fin 5)), IsBipartiteCorr (qs i) := fun i _ ↦ by
    have hbv := isBipartiteCorr_wiredCorrelationBipartition (hps_v i).1 (hps_v i).2 bp w
    dsimp only [qs, orientCorr]
    cases swap <;> [exact hbv; exact isBipartiteCorr_swapBipartiteParties hbv]
  have hqs_ns : ∀ i ∈ (Finset.univ : Finset (Fin 5)), IsNoSignaling2 (qs i) := fun i _ ↦ by
    have hbn := isNoSignaling2_wiredCorrelationBipartition (hps_v i).2 bp w
    dsimp only [qs, orientCorr]
    cases swap <;> [exact hbn; exact isNoSignaling2_swapBipartiteParties hbn]
  have hver : ∀ (v : Bool) (bp' : TripartiteBipartition),
      bipQuadFunctional (orientCorr swap (wiredCorrelationBipartition bp' w (isoVertex v))) ≤ 1 :=
    fun v bp' ↦ by
      dsimp only [orientCorr]; cases swap <;> [exact bipQuadFunctional_wired_vertex_le_one v bp' w;
        exact bipQuadFunctional_swap_wired_vertex_le_one v bp' w]
  have hsw : ∀ v : Bool, wiredCorrelationBipartition bp w (if !v then
      isotropicBox3 0 (1 / Real.sqrt 2) else isotropicBox3 (1 - 1 / Real.sqrt 2) (1 / Real.sqrt 2))
      = wiredCorrelationBipartition (swapAE bp) w (isoVertex v) := fun v ↦ by
    cases v <;> (simp only [wiredCorrelationBipartition_def, isoVertex, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [swapAE_isotropicBox3])
  have hqs_q : ∀ i : Fin 5, bipQuadFunctional (qs i) ≤ 1 := fun i ↦ by
    fin_cases i
    · dsimp only [qs, ps, orientCorr]; cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact bipQuadFunctional_le_one_of_indep_x (hqs_val 0 (Finset.mem_univ _))
          (hqs_ns 0 (Finset.mem_univ _)) fun x y a b ↦ by
            cases bp <;> simp [wiredCorrelationBipartition_def, wiredCorrelation_apply,
              permuteTripartite_def, isotropicBox3_apply]
      · exact bipQuadFunctional_le_one_of_indep_y (hqs_val 0 (Finset.mem_univ _))
          (hqs_ns 0 (Finset.mem_univ _)) fun x y₁ y₂ a b ↦ by
            cases bp <;> simp [swapBipartiteParties_apply, wiredCorrelationBipartition_def,
              wiredCorrelation_apply, permuteTripartite_def, isotropicBox3_apply]
    · exact hver false bp
    · exact hver true bp
    · have hsw0 := hsw false; simp only [Bool.not_false, ↓reduceIte] at hsw0
      change bipQuadFunctional (orientCorr swap (wiredCorrelationBipartition bp w
        (isotropicBox3 0 (1 / Real.sqrt 2)))) ≤ 1
      rw [hsw0]; exact hver false (swapAE bp)
    · have hsw1 := hsw true; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsw1
      change bipQuadFunctional (orientCorr swap (wiredCorrelationBipartition bp w
        (isotropicBox3 (1 - 1 / Real.sqrt 2) (1 / Real.sqrt 2)))) ≤ 1
      rw [hsw1]; exact hver true (swapAE bp)
  rw [hq_exp]
  calc bipQuadFunctional (fun x y a b ↦ ∑ i : Fin 5, ts i * qs i x y a b)
      ≤ ∑ i : Fin 5, ts i * bipQuadFunctional (qs i) :=
        bipQuadFunctional_finset_convex Finset.univ ts qs (fun i _ ↦ hts0 i) hqs_val hqs_ns
    _ ≤ ∑ i : Fin 5, ts i * 1 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hqs_q i) (hts0 i)
    _ = 1 := by simp [hts1]

/-- **Universal quadratic bound across all deterministic wirings and all six bipartitions on the
Tsirelson pentagon**: for $\alpha, \gamma \in [0, 1/\sqrt{2}]$ with $\alpha + \gamma \le 1$, every
`bp : TripartiteBipartition` and `w : Wiring` satisfies `bipQuadFunctional ≤ 1`. -/
theorem bipQuadFunctional_wiredCorrelationBipartition_pentagon_le_one {α γ : ℝ} (hα0 : 0 ≤ α)
    (hγ0 : 0 ≤ γ) (hα : α ≤ 1 / Real.sqrt 2) (hγ : γ ≤ 1 / Real.sqrt 2) (hsum : α + γ ≤ 1)
    (bp : TripartiteBipartition) (w : Wiring) :
    bipQuadFunctional (wiredCorrelationBipartition bp w (isotropicBox3 α γ)) ≤ 1 :=
  pentagon_quad_aux bp w false hα0 hγ0 hα hγ hsum

/-- **Universal quadratic bound under party-swap across all wirings and all six bipartitions on the
Tsirelson pentagon**. -/
theorem bipQuadFunctional_swap_wiredCorrelationBipartition_pentagon_le_one {α γ : ℝ}
    (hα0 : 0 ≤ α) (hγ0 : 0 ≤ γ) (hα : α ≤ 1 / Real.sqrt 2) (hγ : γ ≤ 1 / Real.sqrt 2)
    (hsum : α + γ ≤ 1) (bp : TripartiteBipartition) (w : Wiring) :
    bipQuadFunctional
      (swapBipartiteParties (wiredCorrelationBipartition bp w (isotropicBox3 α γ))) ≤ 1 :=
  pentagon_quad_aux bp w true hα0 hγ0 hα hγ hsum

/-- **All-wiring bipartite $\mathcal{IC}$ across all six bipartitions on the Tsirelson pentagon**:
for every $\alpha, \gamma \in [0, 1/\sqrt{2}]$ with $\alpha + \gamma \le 1$, every bipartition `bp`,
and every deterministic wiring `w`, `wiredCorrelationBipartition bp w (isotropicBox3 α γ)`
satisfies both Eq. (6) (`\label{eq:firstICnoisy}`) and repaired Eq. (7) (`\label{eq:recentIC}`)
across every BSC flip rate $\varepsilon \in [0, 1]$. -/
theorem bipartiteProtocolIC_wiredCorrelationBipartition_pentagon {α γ : ℝ} (hα0 : 0 ≤ α)
    (hγ0 : 0 ≤ γ) (hα : α ≤ 1 / Real.sqrt 2) (hγ : γ ≤ 1 / Real.sqrt 2) (hsum : α + γ ≤ 1)
    (bp : TripartiteBipartition) (w : Wiring)
    (hq : IsBipartiteCorr (wiredCorrelationBipartition bp w (isotropicBox3 α γ)) :=
      isBipartiteCorr_wiredCorrelationBipartition (isTripartiteCorr_isotropicBox3 hα0 hγ0 hsum)
        (isNoSignaling3_isotropicBox3 α γ) bp w) :
    BipartiteProtocolIC (wiredCorrelationBipartition bp w (isotropicBox3 α γ)) hq :=
  bipartiteProtocolIC_of_bipQuadFunctional_le_one hq
    (isNoSignaling2_wiredCorrelationBipartition (isNoSignaling3_isotropicBox3 α γ) bp w)
    (bipQuadFunctional_wiredCorrelationBipartition_pentagon_le_one hα0 hγ0 hα hγ hsum bp w)

/-- **All-wiring bipartite $\mathcal{IC}$ in the party-swapped RAC orientation** across all six
bipartitions and all deterministic wirings on the Tsirelson pentagon. -/
theorem bipartiteProtocolIC_swap_wiredCorrelationBipartition_pentagon {α γ : ℝ} (hα0 : 0 ≤ α)
    (hγ0 : 0 ≤ γ) (hα : α ≤ 1 / Real.sqrt 2) (hγ : γ ≤ 1 / Real.sqrt 2) (hsum : α + γ ≤ 1)
    (bp : TripartiteBipartition) (w : Wiring)
    (hq : IsBipartiteCorr
        (swapBipartiteParties (wiredCorrelationBipartition bp w (isotropicBox3 α γ))) :=
      isBipartiteCorr_swapBipartiteParties
        (isBipartiteCorr_wiredCorrelationBipartition (isTripartiteCorr_isotropicBox3 hα0 hγ0 hsum)
          (isNoSignaling3_isotropicBox3 α γ) bp w)) :
    BipartiteProtocolIC
      (swapBipartiteParties (wiredCorrelationBipartition bp w (isotropicBox3 α γ))) hq :=
  bipartiteProtocolIC_of_bipQuadFunctional_le_one hq
    (isNoSignaling2_swapBipartiteParties
      (isNoSignaling2_wiredCorrelationBipartition (isNoSignaling3_isotropicBox3 α γ) bp w))
    (bipQuadFunctional_swap_wiredCorrelationBipartition_pentagon_le_one hα0 hγ0 hα hγ hsum bp w)

end PentagonCertificate

end Papers.arxiv_2405_20115

end
