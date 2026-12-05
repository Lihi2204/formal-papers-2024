module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Characterizing GSVD by singular
   value expansion of linear operators and its computation", arXiv:2404.00655 (v1),
   https://arxiv.org/abs/2404.00655. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00655.GSVDCharacterization
public import Papers.arxiv_2404_00655.SVECharacterization
public import Papers.arxiv_2404_00655.GSVDExactTermination
public import Papers.arxiv_2404_00655.GSVDConvergence

import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Section 6 Analytical Test Pairs, Joint Witnesses, and Compiled Errata Counterexamples

This module formalizes the constructive Section 6 matrix pairs, joint-satisfiability witnesses,
and compiled errata counterexamples for `arXiv:2404.00655v1` under standard Lean axioms:

1. **Section 6 regular and nonregular analytical test pairs** (`Examples 1, 3, 4`):
   `diag_orth_scaled_gsvd_regular` and `diag_orth_scaled_gsvd_nonregular`.
2. **Joint-satisfiability witnesses**: `PaperGSVD.exists_isSVE_A_and_L` (realizing Theorems
   3.2–3.3 for arbitrary `{A, L}`) and `exists_ggkbGSVD_ritz_convergence_fin_three` (concrete
   non-degenerate `Fin 3` system satisfying all hypotheses and conclusions of Theorem 5.4 and
   Theorem 5.3).
3. **Compiled errata counterexamples**: `erratum_trivial_pL_counterexample` (Eq. (2.3)),
   `erratum_lem_deg_rhs_counterexample` (Eq. (4.8)), and
   `erratum_thm_conv_chebyshev_exponent_counterexample` (Eq. (5.11)).

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2404.00655v1`),
Section 6 (Examples 1, 3, 4) and Eqs. (2.3), (4.11), and (5.11) (see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2404_00655

open Polynomial
open scoped Matrix

private lemma rank_of_gram_one {m n : ℕ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hK : Kᵀ * K = 1) : K.rank = n := by
  have hlo : n ≤ K.rank := by
    calc n = (1 : Matrix (Fin n) (Fin n) ℝ).rank := by simp [Matrix.rank_one]
      _ = (Kᵀ * K).rank := by rw [hK]
      _ ≤ K.rank := Matrix.rank_mul_le_right Kᵀ K
  exact le_antisymm (Matrix.rank_le_width K) hlo

private lemma rank_mul_isUnit_right {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsUnit U) : (K * U).rank = K.rank := by
  rcases hU with ⟨u, rfl⟩
  refine le_antisymm (Matrix.rank_mul_le_left K _) ?_
  calc K.rank
      = ((K * (u : Matrix (Fin n) (Fin n) ℝ)) * (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ)).rank := by
          simp [Matrix.mul_assoc]
    _ ≤ (K * (u : Matrix (Fin n) (Fin n) ℝ)).rank := Matrix.rank_mul_le_left _ _

private lemma diag_orth_X_inv {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 < d i) :
    IsUnit ((Matrix.diagonal d)⁻¹ * W) ∧ IsUnit (Wᵀ * Matrix.diagonal d) ∧
      ((Matrix.diagonal d)⁻¹ * W)⁻¹ = Wᵀ * Matrix.diagonal d := by
  have hWtW : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hW
  have hWWt : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hW
  have hD_unit : IsUnit (Matrix.diagonal d) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (hd i).ne')
  have hD_det : IsUnit (Matrix.diagonal d).det := (Matrix.isUnit_iff_isUnit_det _).mp hD_unit
  have hDinv_unit : IsUnit (Matrix.diagonal d)⁻¹ :=
    ⟨⟨(Matrix.diagonal d)⁻¹, Matrix.diagonal d, Matrix.nonsing_inv_mul _ hD_det,
      Matrix.mul_nonsing_inv _ hD_det⟩, rfl⟩
  have hW_unit : IsUnit W := ⟨⟨W, Wᵀ, hWWt, hWtW⟩, rfl⟩
  have hWt_unit : IsUnit Wᵀ := ⟨⟨Wᵀ, W, hWtW, hWWt⟩, rfl⟩
  refine ⟨hDinv_unit.mul hW_unit, hWt_unit.mul hD_unit, Matrix.inv_eq_right_inv ?_⟩
  calc (Matrix.diagonal d)⁻¹ * W * (Wᵀ * Matrix.diagonal d)
      = (Matrix.diagonal d)⁻¹ * (W * Wᵀ) * Matrix.diagonal d := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [hWWt, Matrix.mul_one, Matrix.nonsing_inv_mul _ hD_det]

/-- **Section 6 Regular Test Pair (Examples 1 & 4)**: for $A = C_A W^\top D$ and $L = S_L W^\top D$
with $W \in O(n)$ and $D = \mathrm{diag}(d)$ ($d_i > 0$), $\{A, L\}$ admits a canonical regular
`PaperGSVD` with $P_A = P_L = I_n$, $X = D^{-1} W$, and generalized singular values $c_i / s_i$. -/
theorem diag_orth_scaled_gsvd_regular {n q₁ q₂ q₃ : ℕ} (hq : q₁ + q₂ + q₃ = n)
    (cMid sMid : Fin q₂ → ℝ)
    (hmid : ∀ i : Fin q₂,
      0 < cMid i ∧ cMid i < 1 ∧ 0 < sMid i ∧ sMid i < 1 ∧ cMid i ^ 2 + sMid i ^ 2 = 1)
    (hc_anti : Antitone cMid) (hs_mono : Monotone sMid)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 < d i) :
    let C_A := factorCA (le_of_eq hq) q₁ q₂ cMid
    let S_L := factorSL (le_of_eq hq) q₁ q₂ sMid
    let A := C_A * Wᵀ * Matrix.diagonal d
    let L := S_L * Wᵀ * Matrix.diagonal d
    ∃ G : PaperGSVD A L,
      G.q₁ = q₁ ∧ G.q₂ = q₂ ∧ G.q₃ = q₃ ∧ G.P_A = 1 ∧ G.P_L = 1 ∧
        G.X = (Matrix.diagonal d)⁻¹ * W ∧
        (∀ i : Fin n,
          A *ᵥ (fun r ↦ G.X r i) = gsvdCos n q₁ q₂ cMid i • (Pi.single i (1 : ℝ) : Fin n → ℝ)) ∧
        (∀ i : Fin n,
          L *ᵥ (fun r ↦ G.X r i) = gsvdSin n q₁ q₂ sMid i • (Pi.single i (1 : ℝ) : Fin n → ℝ)) ∧
        (∀ (i : Fin n) (hi : i.1 < G.rank),
          gsvdVal G.rank G.q₁ G.q₂ G.cMid G.sMid ⟨i.1, hi⟩ = gsvdVal n q₁ q₂ cMid sMid i) := by
  intro C_A S_L A L
  obtain ⟨hX_unit, hWD_unit, hX_inv⟩ := diag_orth_X_inv hW hd
  let X := (Matrix.diagonal d)⁻¹ * W; let K₀ := Matrix.stackRows C_A S_L
  have hK₀_gram : K₀ᵀ * K₀ = 1 := by
    rw [Matrix.transpose_stackRows_mul_stackRows]
    have hgram := Matrix.gsvdSigmaB_transpose_mul_self_add_sigmaC (m := n) (p := n)
      (k := q₁ + q₂ + q₃) (r := q₁) (s := q₂) (by omega) (by omega)
      (fun i ↦ (hmid i).2.2.2.2)
    ext a b; have hg := congrFun (congrFun hgram ⟨a.1, by omega⟩) ⟨b.1, by omega⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.ext_iff] at hg ⊢
    simp only [C_A, S_L, factorCA_apply, factorSL_apply, sigmaA_def, sigmaL_def,
      show a.1 < q₁ + q₂ + q₃ by omega, show b.1 < q₁ + q₂ + q₃ by omega, dite_eq_left]
    exact hg
  have hK_eq : Matrix.stackRows A L = K₀ * (Wᵀ * Matrix.diagonal d) := by
    rw [show K₀ = Matrix.stackRows C_A S_L from rfl, Matrix.stackRows_mul]
    simp [A, L, Matrix.mul_assoc]
  have hCA_diag : C_A = Matrix.diagonal (gsvdCos n q₁ q₂ cMid) := by
    ext i j; simp only [C_A, factorCA_apply, sigmaA_apply, gsvdCos_def, Matrix.diagonal_apply,
      show j.1 < q₁ + q₂ + q₃ by omega, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij; split_ifs <;> first | rfl | omega
    · have : i.1 ≠ j.1 := Fin.val_ne_of_ne hij; split_ifs <;> first | rfl | omega
  have hSL_diag : S_L = Matrix.diagonal (gsvdSin n q₁ q₂ sMid) := by
    have hadd : ∀ a b : ℕ, a + (q₁ + q₂ + q₃) = b + n ↔ a = b := fun a b ↦ by omega
    ext i j; simp only [S_L, factorSL_apply, sigmaL_apply, Matrix.diagonal_apply,
      show j.1 < q₁ + q₂ + q₃ by omega, ↓reduceDIte, hadd]
    by_cases hij : i = j
    · subst hij; rcases lt_or_ge i.1 q₁ with h1 | h1
      · have h2 : ¬(q₁ + q₂ ≤ i.1) := by omega
        simp [Nat.not_le.mpr h1, h2, gsvdSin_of_lt _ h1]
      · rcases lt_or_ge i.1 (q₁ + q₂) with h2 | h2
        · simp [h1, h2]
        · simp [h2, Nat.not_lt.mpr h2]
    · have : i.1 ≠ j.1 := Fin.val_ne_of_ne hij; simp [hij, this]
  let G : PaperGSVD A L := {
    q₁ := q₁, q₂ := q₂, q₃ := q₃,
    rank_eq := by rw [hK_eq, rank_mul_isUnit_right K₀ hWD_unit,
      rank_of_gram_one hK₀_gram, hq],
    le_n := le_of_eq hq, le_m := by omega, le_p := by omega, cMid := cMid, sMid := sMid,
    P_A := 1, P_L := 1, X := X, P_A_mem_orth := one_mem _, P_L_mem_orth := one_mem _,
    X_isUnit := hX_unit, mid_spec := hmid, cMid_anti := hc_anti, sMid_mono := hs_mono,
    A_eq := by dsimp only [A, C_A, X]; rw [Matrix.one_mul, hX_inv, Matrix.mul_assoc],
    L_eq := by dsimp only [L, S_L, X]; rw [Matrix.one_mul, hX_inv, Matrix.mul_assoc] }
  have hX_det := (Matrix.isUnit_iff_isUnit_det _).mp hX_unit
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, rfl, fun i ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · have hAX : A * X = Matrix.diagonal (gsvdCos n q₁ q₂ cMid) := by
      rw [← hCA_diag]; dsimp only [A, X]
      rw [Matrix.mul_assoc C_A, Matrix.mul_assoc C_A, ← hX_inv, Matrix.nonsing_inv_mul _ hX_det,
        Matrix.mul_one]
    ext r; by_cases hir : r = i
    · subst hir
      simpa [G, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hAX r) r
    · have h := congrFun (congrFun hAX r) i
      simpa [G, Matrix.mul_apply, Matrix.mulVec, dotProduct, hir] using h
  · have hLX : L * X = Matrix.diagonal (gsvdSin n q₁ q₂ sMid) := by
      rw [← hSL_diag]; dsimp only [L, X]
      rw [Matrix.mul_assoc S_L, Matrix.mul_assoc S_L, ← hX_inv, Matrix.nonsing_inv_mul _ hX_det,
        Matrix.mul_one]
    ext r; by_cases hir : r = i
    · subst hir
      simpa [G, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hLX r) r
    · have h := congrFun (congrFun hLX r) i
      simpa [G, Matrix.mul_apply, Matrix.mulVec, dotProduct, hir] using h
  · rw [gsvdVal_def, gsvdVal_def, gsvdCos_def, gsvdCos_def, gsvdSin_def, gsvdSin_def]

/-- **Section 6 Nonregular Test Pair (Example 3)**: for $A = C_A W^\top D$ and
$L = S_L^{\mathrm{top}} W^\top D$ with rank $r \le \min(m, p, n)$, $W \in O(n)$, and
$D = \mathrm{diag}(d)$ ($d_i > 0$), $\{A, L\}$ admits a canonical nonregular `PaperGSVD` with
$P_A = I_m$, cyclic permutation matrix $P_L \in O(p)$ aligning $\Sigma_L$, $X = D^{-1} W$, and
generalized singular values $c_i / s_i$ for $1 \le i \le r$. -/
theorem diag_orth_scaled_gsvd_nonregular {m n p r : ℕ} (hm : r ≤ m) (hp : r ≤ p) (hr : r ≤ n)
    (c s : Fin r → ℝ)
    (hcs : ∀ i : Fin r, 0 < c i ∧ c i < 1 ∧ 0 < s i ∧ s i < 1 ∧ c i ^ 2 + s i ^ 2 = 1)
    (hc_anti : Antitone c) (hs_mono : Monotone s)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 < d i) :
    let C_A : Matrix (Fin m) (Fin n) ℝ := factorCA hr 0 r c
    let S_L_top : Matrix (Fin p) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if h : i.1 = j.1 ∧ j.1 < r then s ⟨j.1, h.2⟩ else 0
    let A := C_A * Wᵀ * Matrix.diagonal d
    let L := S_L_top * Wᵀ * Matrix.diagonal d
    ∃ G : PaperGSVD A L,
      G.q₁ = 0 ∧ G.q₂ = r ∧ G.q₃ = 0 ∧ G.P_A = 1 ∧ G.X = (Matrix.diagonal d)⁻¹ * W ∧
        (∀ i : Fin r, A *ᵥ (fun row ↦ G.X row ⟨i.1, lt_of_lt_of_le i.2 hr⟩) =
          c i • (Pi.single ⟨i.1, lt_of_lt_of_le i.2 hm⟩ (1 : ℝ) : Fin m → ℝ)) ∧
        (∀ i : Fin r, L *ᵥ (fun row ↦ G.X row ⟨i.1, lt_of_lt_of_le i.2 hr⟩) =
          s i • (Pi.single ⟨i.1, lt_of_lt_of_le i.2 hp⟩ (1 : ℝ) : Fin p → ℝ)) ∧
        (∀ (i : Fin r) (hi : i.1 < G.rank),
          gsvdVal G.rank G.q₁ G.q₂ G.cMid G.sMid ⟨i.1, hi⟩ = ENNReal.ofReal (c i / s i)) := by
  intro C_A S_L_top A L
  obtain ⟨hX_unit, hWD_unit, hX_inv⟩ := diag_orth_X_inv hW hd
  let X := (Matrix.diagonal d)⁻¹ * W
  let P_L : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun i j ↦ if (i.1 + (p - r)) % p = j.1 then 1 else 0
  have hP_L_orth : P_L ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext a b; by_cases hab : a = b
    · subst hab
      let j₀ : Fin p := ⟨(a.1 + (p - r)) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.2)⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single j₀
        (fun t _ ht ↦ by simp [P_L, Matrix.transpose_apply, show (a.1 + (p - r)) % p ≠ t.1 from
          fun h ↦ ht (Fin.ext h.symm)]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      simp [P_L, j₀]
    · rw [Matrix.mul_apply, Finset.sum_eq_zero fun t _ ↦ by
        simp only [P_L, Matrix.of_apply, Matrix.transpose_apply]; split_ifs with h1 h2
        · exfalso; apply hab; apply Fin.ext
          have ha_lt := a.2; have hb_lt := b.2
          have := congrArg (fun x ↦ (x + r) % p) (h1.trans h2.symm)
          rwa [Nat.mod_add_mod, Nat.mod_add_mod, show a.1 + (p - r) + r = a.1 + p by omega,
            show b.1 + (p - r) + r = b.1 + p by omega, Nat.add_mod_right, Nat.add_mod_right,
            Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at this
        · rw [mul_zero]
        · rw [zero_mul]
        · rw [zero_mul]]
      simp [hab]
  have hS_L_eq : P_L * factorSL hr 0 r s = S_L_top := by
    ext i j
    simp only [Matrix.mul_apply, P_L, factorSL_apply, sigmaL_apply, S_L_top, Matrix.of_apply]
    let k₀ : Fin p := ⟨(i.1 + (p - r)) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
    rw [Finset.sum_eq_single k₀ (fun t _ ht ↦ by
      simp [show (i.1 + (p - r)) % p ≠ t.1 from fun h ↦ ht (Fin.ext h.symm)])
      (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    simp only [k₀, ↓reduceIte, one_mul, zero_add]
    by_cases hjr : j.1 < r
    · simp only [hjr, ↓reduceDIte]
      by_cases hir : i.1 < r
      · have hk0 : (i.1 + (p - r)) % p = i.1 + (p - r) := Nat.mod_eq_of_lt (by omega)
        simp only [hk0]
        by_cases hij : i.1 = j.1
        · have hcond : 0 ≤ j.1 ∧ True ∧ i.1 + (p - r) + r = j.1 + p :=
            ⟨Nat.zero_le _, trivial, by omega⟩
          rw [dite_eq_left hcond, dite_eq_left ⟨hij, trivial⟩]
          exact congrArg s (Fin.ext (Nat.sub_zero _))
        · have hne1 : ¬(0 ≤ j.1 ∧ True ∧ i.1 + (p - r) + r = j.1 + p) := by
            rintro ⟨_, _, heq⟩; omega
          have hne2 : ¬(r ≤ j.1 ∧ True ∧ i.1 + (p - r) + r = j.1 + p) := by
            rintro ⟨_, _, heq⟩; omega
          have hne3 : ¬(i.1 = j.1 ∧ True) := fun h ↦ hij h.1
          rw [dite_eq_right hne1, ite_eq_right hne2, dite_eq_right hne3]
      · have hk0 : (i.1 + (p - r)) % p = i.1 - r := by
          rw [show i.1 + (p - r) = (i.1 - r) + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        simp only [hk0]
        have hne1 : ¬(0 ≤ j.1 ∧ True ∧ (i.1 - r) + r = j.1 + p) := by
          rintro ⟨_, _, heq⟩; omega
        have hne2 : ¬(r ≤ j.1 ∧ True ∧ (i.1 - r) + r = j.1 + p) := by
          rintro ⟨_, _, heq⟩; omega
        have hne3 : ¬(i.1 = j.1 ∧ True) := fun h ↦ hir (h.1 ▸ hjr)
        rw [dite_eq_right hne1, ite_eq_right hne2, dite_eq_right hne3]
    · simp [hjr]
  let P_top : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let K_r : Matrix (Fin (m + p)) (Fin r) ℝ :=
    Matrix.stackRows (sigmaA m r 0 r c) (Matrix.of fun i j ↦ if i.1 = j.1 then s j else 0)
  have hK₀_eq : Matrix.stackRows C_A S_L_top = K_r * P_top := by
    ext i j; simp only [Matrix.stackRows_apply, Matrix.mul_apply, K_r, P_top, C_A, S_L_top,
      factorCA_apply, sigmaA_apply, Matrix.of_apply]
    by_cases hjr : j.1 < r
    · rw [Finset.sum_eq_single ⟨j.1, hjr⟩
        (fun t _ ht ↦ by simp [show t.1 ≠ j.1 from fun h ↦ ht (Fin.ext h)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, mul_one, hjr, ↓reduceDIte, and_true]
      split_ifs <;> rfl
    · rw [Finset.sum_eq_zero (fun t _ ↦ by simp [show t.1 ≠ j.1 by omega])]
      simp [hjr]
  have hPtP : P_top * P_topᵀ = 1 := by
    ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single ⟨a.1, lt_of_lt_of_le a.2 hr⟩
      (fun t _ ht ↦ by simp [P_top, show a.1 ≠ t.1 from fun h ↦ ht (Fin.ext h.symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hab : a = b
    · subst hab; simp [P_top]
    · simp [P_top, hab, Fin.val_ne_of_ne (Ne.symm hab)]
  have hKr_gram : K_rᵀ * K_r = 1 := by
    rw [Matrix.transpose_stackRows_mul_stackRows]; ext a b
    have ha : (sigmaA m r 0 r c)ᵀ * sigmaA m r 0 r c = Matrix.diagonal (fun j ↦ c j ^ 2) := by
      simpa [sigmaA_def] using Matrix.gsvdSigmaB_transpose_mul_self (m := m) (k := r) (r := 0)
        (s := r) (by omega) c
    have hb : (Matrix.of fun (i : Fin p) (j : Fin r) ↦ if i.1 = j.1 then s j else 0)ᵀ *
        (Matrix.of fun (i : Fin p) (j : Fin r) ↦ if i.1 = j.1 then s j else 0) =
        Matrix.diagonal (fun j ↦ s j ^ 2) := by
      ext u v; rw [Matrix.mul_apply, Finset.sum_eq_single ⟨u.1, lt_of_lt_of_le u.2 hp⟩
        (fun t _ ht ↦ by simp [show t.1 ≠ u.1 from fun h ↦ ht (Fin.ext h)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      by_cases huv : u = v
      · subst huv; simp [sq]
      · simp [huv, Fin.val_ne_of_ne huv]
    rw [Matrix.add_apply, ha, hb]
    by_cases hab : a = b
    · subst hab; simp [(hcs a).2.2.2.2]
    · simp [hab]
  have hK₀_rank : (Matrix.stackRows C_A S_L_top).rank = r := by
    have hr1 : K_r.rank = r := rank_of_gram_one hKr_gram
    refine le_antisymm (by rw [hK₀_eq]; exact (Matrix.rank_mul_le_left K_r P_top).trans_eq hr1) ?_
    calc r = K_r.rank := hr1.symm
      _ = (Matrix.stackRows C_A S_L_top * P_topᵀ).rank := by
          rw [hK₀_eq, Matrix.mul_assoc, hPtP, Matrix.mul_one]
      _ ≤ (Matrix.stackRows C_A S_L_top).rank := Matrix.rank_mul_le_left _ _
  have hK_eq : Matrix.stackRows A L = Matrix.stackRows C_A S_L_top * (Wᵀ * Matrix.diagonal d) := by
    rw [Matrix.stackRows_mul]; simp [A, L, Matrix.mul_assoc]
  have hCA_eq : factorCA (by omega : 0 + r + 0 ≤ n) 0 r c = C_A := by
    ext row col; simp only [C_A, factorCA_apply, sigmaA_apply]
    split_ifs <;> first | rfl | omega
  have hSL_eq : factorSL (p := p) (by omega : 0 + r + 0 ≤ n) 0 r s = factorSL hr 0 r s := by
    ext row col; simp only [factorSL_apply, sigmaL_apply]
    split_ifs <;> first | rfl | omega
  let G : PaperGSVD A L := {
    q₁ := 0, q₂ := r, q₃ := 0,
    rank_eq := by rw [hK_eq, rank_mul_isUnit_right _ hWD_unit, hK₀_rank]; omega,
    le_n := by omega, le_m := by omega, le_p := by omega, cMid := c, sMid := s,
    P_A := 1, P_L := P_L, X := X,
    P_A_mem_orth := one_mem _, P_L_mem_orth := hP_L_orth, X_isUnit := hX_unit,
    mid_spec := hcs, cMid_anti := hc_anti, sMid_mono := hs_mono,
    A_eq := by rw [Matrix.one_mul, hCA_eq]; dsimp only [A, X]; rw [hX_inv, Matrix.mul_assoc],
    L_eq := by rw [hSL_eq, hS_L_eq]; dsimp only [L, X]; rw [hX_inv, Matrix.mul_assoc] }
  have hX_det := (Matrix.isUnit_iff_isUnit_det _).mp hX_unit
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, fun i ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · have hAX : A * X = C_A := by
      dsimp only [A, X]
      rw [Matrix.mul_assoc C_A, Matrix.mul_assoc C_A, ← hX_inv, Matrix.nonsing_inv_mul _ hX_det,
        Matrix.mul_one]
    ext row; have h := congrFun (congrFun hAX row) ⟨i.1, lt_of_lt_of_le i.2 hr⟩
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, C_A, factorCA_apply, sigmaA_apply,
      i.2, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff] at h ⊢
    change ∑ x, A row x * X x ⟨i.1, lt_of_lt_of_le i.2 hr⟩ = _
    by_cases hir : row.1 = i.1 <;> simp_all
  · have hLX : L * X = S_L_top := by
      dsimp only [L, X]
      rw [Matrix.mul_assoc S_L_top, Matrix.mul_assoc S_L_top, ← hX_inv,
        Matrix.nonsing_inv_mul _ hX_det, Matrix.mul_one]
    ext row; have h := congrFun (congrFun hLX row) ⟨i.1, lt_of_lt_of_le i.2 hr⟩
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, S_L_top, Matrix.of_apply, i.2,
      and_true, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff] at h ⊢
    change ∑ x, L row x * X x ⟨i.1, lt_of_lt_of_le i.2 hr⟩ = _
    by_cases hir : row.1 = i.1 <;> simp_all
  · simp [G, gsvdVal_def]

/-- **Joint Satisfiability of SVE Characterization (Theorems 3.2–3.3)**: for every matrix pair
`{A, L}`, there exists `D : PaperGSVD A L` satisfying the standing range condition `x_i ∈ range M`
(Eq. (2.4)) on `D.X₁` and hence jointly witnessing `PaperGSVD.X₁_isMOrthonormalCols`,
`PaperGSVD.isSVE_A`, and `PaperGSVD.isSVE_L`. -/
theorem PaperGSVD.exists_isSVE_A_and_L {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) :
    let M := Aᵀ * A + Lᵀ * L
    ∃ D : PaperGSVD A L,
      (∀ j : Fin D.rank, (fun i ↦ D.X₁ i j) ∈ LinearMap.range M.mulVecLin) ∧
      IsMOrthonormalCols M D.X₁ ∧
      A * D.X₁ = D.P_A * sigmaA m D.rank D.q₁ D.q₂ D.cMid ∧
      L * D.X₁ = D.P_L * sigmaL p D.rank D.q₁ D.q₂ D.sMid ∧
      IsSVE A M D.X₁ D.P_A (gsvdCos D.rank D.q₁ D.q₂ D.cMid) ∧
      IsSVE L M (D.X₁.submatrix id Fin.rev) (D.P_L.submatrix id (permL_equiv D.le_p))
        (fun j ↦ gsvdSin D.rank D.q₁ D.q₂ D.sMid j.rev) := by
  intro M
  obtain ⟨D₀⟩ := exists_paperGSVD A L
  obtain ⟨Xbar, hXbar_unit, _, _, hA_eq, hL_eq, hXbar₁_orth⟩ := D₀.exists_proj_X
  let D : PaperGSVD A L := {
    q₁ := D₀.q₁, q₂ := D₀.q₂, q₃ := D₀.q₃, rank_eq := D₀.rank_eq,
    le_n := D₀.le_n, le_m := D₀.le_m, le_p := D₀.le_p,
    cMid := D₀.cMid, sMid := D₀.sMid, P_A := D₀.P_A, P_L := D₀.P_L, X := Xbar,
    P_A_mem_orth := D₀.P_A_mem_orth, P_L_mem_orth := D₀.P_L_mem_orth,
    X_isUnit := hXbar_unit, mid_spec := D₀.mid_spec,
    cMid_anti := D₀.cMid_anti, sMid_mono := D₀.sMid_mono,
    A_eq := hA_eq, L_eq := hL_eq }
  have hx : ∀ j : Fin D.rank, (fun i ↦ D.X₁ i j) ∈ LinearMap.range M.mulVecLin := fun j ↦
    hXbar₁_orth.1 j
  obtain ⟨hAX₁, hLX₁⟩ := D.mul_X₁_eq
  obtain ⟨hSVE_A, _⟩ := D.isSVE_A hx
  obtain ⟨_, _, hSVE_L, _⟩ := D.isSVE_L hx
  exact ⟨D, hx, D.X₁_isMOrthonormalCols hx, hAX₁, hLX₁, hSVE_A, hSVE_L⟩

private lemma mNorm_one_ne_zero_of_entry {d : ℕ} {w : Fin d → ℝ} (r : Fin d) (hr : w r ≠ 0) :
    mNorm (1 : Matrix (Fin d) (Fin d) ℝ) w ≠ 0 := by
  have hpos : 0 < mInner (1 : Matrix (Fin d) (Fin d) ℝ) w w := by
    rw [mInner_def, Matrix.one_mulVec, dotProduct]
    have hsq : 0 < w r * w r := mul_self_pos.mpr hr
    have hle : w r * w r ≤ ∑ s : Fin d, w s * w s :=
      Finset.single_le_sum (fun s _ ↦ mul_self_nonneg (w s)) (Finset.mem_univ r)
    linarith
  rw [mNorm_def]; exact (Real.sqrt_pos.mpr hpos).ne'

/-- **Joint Satisfiability Witness for Theorems 5.3 & 5.4**: constructs a non-degenerate `Fin 3`
GSVD pair `A = diag(1, 3/5, 0)`, `L = diag(0, 4/5, 1)`, `b = ![1, 1, 1]` satisfying every hypothesis
of `ggkbGSVD_ritz_convergence` (`k = 2`, `i = 0`, `D.rank = 3`) and `ggkbGSVD_exact_at_ggkbTermIdx`
(`ggkbTermIdx A M 1 b = 2`), establishing that both Theorem 5.3 and Theorem 5.4 are jointly
non-vacuous. -/
theorem exists_ggkbGSVD_ritz_convergence_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, (3 / 5 : ℝ), 0]
    let L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, (4 / 5 : ℝ), 1]
    let M : Matrix (Fin 3) (Fin 3) ℝ := Aᵀ * A + Lᵀ * L
    let b : Fin 3 → ℝ := ![1, 1, 1]
    ∃ (D : PaperGSVD A L) (Y_2 : Matrix (Fin 3) (Fin 2) ℝ) (H_2 : Matrix (Fin 2) (Fin 2) ℝ)
      (θ : Fin 2 → ℝ) (hr_pos : 0 < D.rank) (h1 : 1 < D.rank),
      D.rank = 3 ∧ D.q₁ = 1 ∧ D.q₂ = 1 ∧ D.q₃ = 1 ∧
      ggkbTermIdx A M 1 b = 2 ∧
      (∀ j < 2, ggkbAlpha A M 1 b j ≠ 0 ∧ ggkbBeta A M 1 b j ≠ 0) ∧
      ggkbBidiag A M 1 b 2 = Y_2 * Matrix.diagonal θ * H_2ᵀ ∧
      Y_2ᵀ * Y_2 = 1 ∧ H_2ᵀ * H_2 = 1 ∧
      (∀ j : Fin 2, 0 ≤ θ j) ∧ Antitone θ ∧
      (let r := D.rank
      let c := gsvdCos r D.q₁ D.q₂ D.cMid
      let i0 : Fin r := ⟨0, hr_pos⟩
      let ip1 : Fin r := ⟨1, h1⟩
      let last : Fin r := ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩
      let pAi : Fin 3 → ℝ := fun row ↦ D.P_A row ⟨0, by decide⟩
      let ang_i := Real.arccos (|c i0 * (pAi ⬝ᵥ b)| /
        ‖WithLp.toLp 2 ((sigmaA 3 r D.q₁ D.q₂ D.cMid)ᵀ *ᵥ (D.P_Aᵀ *ᵥ b))‖)
      let γ_i := (c i0 ^ 2 - c ip1 ^ 2) / (c ip1 ^ 2 - c last ^ 2)
      let chebVal := (Polynomial.Chebyshev.T ℝ ((2 - 1 : ℕ) : ℤ)).eval (1 + 2 * γ_i)
      0 ≤ c i0 ^ 2 - θ 0 ^ 2 ∧
        c i0 ^ 2 - θ 0 ^ 2 ≤
          (c ⟨0, hr_pos⟩ ^ 2 - c last ^ 2) * (Real.tan ang_i / chebVal) ^ 2 ∧
        c i0 ^ 2 - θ 0 ^ 2 ≤
          (c ⟨0, hr_pos⟩ ^ 2 - c last ^ 2) * (Real.tan ang_i / chebVal)) := by
  intro A L M b
  have hM_one : M = 1 := by
    dsimp only [M, A, L]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hrank : (Matrix.stackRows A L).rank = 3 := by
    refine rank_of_gram_one ?_
    rw [Matrix.transpose_stackRows_mul_stackRows]; exact hM_one
  let D : PaperGSVD A L := {
    q₁ := 1, q₂ := 1, q₃ := 1, rank_eq := hrank,
    le_n := by decide, le_m := by decide, le_p := by decide,
    cMid := ![3 / 5], sMid := ![4 / 5], P_A := 1, P_L := 1, X := 1,
    P_A_mem_orth := one_mem _, P_L_mem_orth := one_mem _, X_isUnit := isUnit_one,
    mid_spec := fun i ↦ by fin_cases i; norm_num,
    cMid_anti := fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl,
    sMid_mono := fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl,
    A_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, factorCA_apply, sigmaA_apply],
    L_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [L, factorSL_apply, sigmaL_apply] }
  have hnb1 : ∀ j < 2, ggkbAlpha A 1 1 b j ≠ 0 ∧ ggkbBeta A 1 1 b j ≠ 0 := by
    have hβ0 : ggkbBeta A 1 1 b 0 ≠ 0 := by
      rw [ggkbBeta_zero]
      exact mNorm_one_ne_zero_of_entry 0 (by simp [b])
    have hb_norm : mNorm 1 b ≠ 0 := by rwa [← ggkbBeta_zero A 1 1 b]
    have hu0_eq : ggkbU A 1 1 b 0 = (mNorm 1 b)⁻¹ • b := by
      rw [ggkbU_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hb_norm]
    have hu0_ne : ggkbU A 1 1 b 0 0 ≠ 0 ∧ ggkbU A 1 1 b 0 1 ≠ 0 ∧ ggkbU A 1 1 b 0 2 ≠ 0 := by
      rw [hu0_eq]; simp [b, hb_norm]
    have hα0 : ggkbAlpha A 1 1 b 0 ≠ 0 := by
      rw [ggkbAlpha_zero, Matrix.pinv_one, Matrix.one_mulVec, Matrix.one_mulVec]
      refine mNorm_one_ne_zero_of_entry 0 ?_
      simpa [A, Matrix.diagonal_transpose, Matrix.mulVec_diagonal] using hu0_ne.1
    have hv0_eq : ggkbV A 1 1 b 0 = (ggkbAlpha A 1 1 b 0)⁻¹ • (Aᵀ *ᵥ ggkbU A 1 1 b 0) := by
      rw [ggkbV_zero]; dsimp only
      rw [← ggkbAlpha_zero A 1 1 b, ite_eq_right_iff.mpr fun h ↦ absurd h hα0,
        Matrix.pinv_one, Matrix.one_mulVec, Matrix.one_mulVec]
    have hv0_0 : ggkbV A 1 1 b 0 0 ≠ 0 := by
      rw [hv0_eq, Pi.smul_apply, smul_eq_mul]
      refine mul_ne_zero (inv_ne_zero hα0) ?_
      simpa [A, Matrix.diagonal_transpose, Matrix.mulVec_diagonal] using hu0_ne.1
    have hv0_1 : ggkbV A 1 1 b 0 1 ≠ 0 := by
      rw [hv0_eq, Pi.smul_apply, smul_eq_mul]
      refine mul_ne_zero (inv_ne_zero hα0) ?_
      have hmul : (Aᵀ *ᵥ ggkbU A 1 1 b 0) 1 = (3 / 5 : ℝ) * ggkbU A 1 1 b 0 1 := by
        simp [A, Matrix.diagonal_transpose, Matrix.mulVec_diagonal]
      rw [hmul]
      exact mul_ne_zero (by norm_num) hu0_ne.2.1
    have hβ1 : ggkbBeta A 1 1 b 1 ≠ 0 := by
      rw [ggkbBeta_succ]
      refine mNorm_one_ne_zero_of_entry 2 ?_
      have hAv2 : (A *ᵥ ggkbV A 1 1 b 0) 2 = 0 := by simp [A, Matrix.mulVec_diagonal]
      rw [Pi.sub_apply, hAv2, zero_sub, neg_ne_zero, Pi.smul_apply, smul_eq_mul]
      exact mul_ne_zero hα0 hu0_ne.2.2
    have hstep := (ggkb_step_relations (A := A) Matrix.PosSemidef.one Matrix.PosDef.one b).2
    have hAtu0 : Aᵀ *ᵥ ggkbU A 1 1 b 0 = ggkbAlpha A 1 1 b 0 • ggkbV A 1 1 b 0 := by
      have h0 := (hstep 0).2
      simpa [Matrix.pinv_one, Matrix.one_mulVec] using h0
    have hβu1 : ggkbBeta A 1 1 b 1 • ggkbU A 1 1 b 1 =
        A *ᵥ ggkbV A 1 1 b 0 - ggkbAlpha A 1 1 b 0 • ggkbU A 1 1 b 0 :=
      eq_sub_of_add_eq' (hstep 0).1.symm
    have hβs1 : ggkbBeta A 1 1 b 1 •
        ((1 : Matrix (Fin 3) (Fin 3) ℝ).pinv *ᵥ (Aᵀ *ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          ggkbU A 1 1 b 1)) - ggkbBeta A 1 1 b 1 • ggkbV A 1 1 b 0) =
        (Aᵀ * A) *ᵥ ggkbV A 1 1 b 0 -
          (ggkbAlpha A 1 1 b 0 ^ 2 + ggkbBeta A 1 1 b 1 ^ 2) • ggkbV A 1 1 b 0 := by
      rw [Matrix.pinv_one, Matrix.one_mulVec, Matrix.one_mulVec, smul_sub, ← Matrix.mulVec_smul,
        hβu1, Matrix.mulVec_sub, Matrix.mulVec_smul, hAtu0, Matrix.mulVec_mulVec, smul_smul,
        smul_smul, ← sq, ← sq, add_smul]
      ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hAtA : Aᵀ * A = Matrix.diagonal ![1, (9 / 25 : ℝ), 0] := by
      dsimp only [A]
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
    have hα1 : ggkbAlpha A 1 1 b 1 ≠ 0 := by
      rw [ggkbAlpha_succ]; by_cases hs0 : ((1 : Matrix (Fin 3) (Fin 3) ℝ).pinv *ᵥ
          (Aᵀ *ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ggkbU A 1 1 b 1)) -
          ggkbBeta A 1 1 b 1 • ggkbV A 1 1 b 0) 0 = 0
      · refine mNorm_one_ne_zero_of_entry 1 fun hs1 ↦ ?_
        have h0' := congrFun hβs1 0; have h1' := congrFun hβs1 1
        rw [hAtA] at h0' h1'
        simp only [Pi.smul_apply, smul_eq_mul, hs0, hs1, mul_zero, Pi.sub_apply,
          Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h0' h1'
        have eq0 : (1 - (ggkbAlpha A 1 1 b 0 ^ 2 + ggkbBeta A 1 1 b 1 ^ 2)) *
            ggkbV A 1 1 b 0 0 = 0 := by linear_combination -h0'
        have eq1 : ((9 / 25 : ℝ) - (ggkbAlpha A 1 1 b 0 ^ 2 + ggkbBeta A 1 1 b 1 ^ 2)) *
            ggkbV A 1 1 b 0 1 = 0 := by linear_combination -h1'
        have c0 := (mul_eq_zero.mp eq0).resolve_right hv0_0
        have c1 := (mul_eq_zero.mp eq1).resolve_right hv0_1
        linarith
      · exact mNorm_one_ne_zero_of_entry 0 hs0
    intro j hj; interval_cases j
    · exact ⟨hα0, hβ0⟩
    · exact ⟨hα1, hβ1⟩
  have hnb : ∀ j < 2, ggkbAlpha A M 1 b j ≠ 0 ∧ ggkbBeta A M 1 b j ≠ 0 := by
    simpa [hM_one] using hnb1
  have hkt : ggkbTermIdx A M 1 b = 2 := by
    rw [ggkbTermIdx_eq_numNonzeroProj rfl D b, numNonzeroGSVDProj_def, activeGSVDEigenvalues_def]
    have hset : (Finset.univ.filter fun i : Fin 3 ↦
          i.1 < D.q₁ + D.q₂ ∧ dotProduct (fun r ↦ D.P_A r i) b ≠ 0) = {0, 1} := by
      ext i; fin_cases i <;> simp [D, b, dotProduct, Fin.sum_univ_three]
    rw [hset]
    have himg : Finset.image (fun i : Fin 3 ↦
        if hi : i.1 < D.q₁ + D.q₂ then
          (gsvdCos (D.q₁ + D.q₂ + D.q₃) D.q₁ D.q₂ D.cMid
            ⟨i.1, Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩) ^ 2
        else 0) {0, 1} = {1, (9 / 25 : ℝ)} := by
      ext x; simp [D, gsvdCos_def]; norm_num
    rw [himg, Finset.card_pair (by norm_num)]
  obtain ⟨S, hS⟩ := Matrix.exists_orderedThinSVD (ggkbBidiag A M 1 b 2)
  have hSc := (Matrix.CompactSVD.isCompactSVD_iff S _).mp ((Matrix.CompactSVD.isOrderedThinSVD_iff
    S _).mp hS).1
  have hS_anti : Antitone S.s := ((Matrix.CompactSVD.isOrderedThinSVD_iff S _).mp hS).2
  have hB : ggkbBidiag A M 1 b 2 = S.U * Matrix.diagonal S.s * S.Vᵀ := hSc.2.2.2
  have hq12 : (0 : Fin 2).1 < D.q₁ + D.q₂ := by dsimp [D]; omega
  have h1r : (0 : Fin 2).1 + 1 < D.rank := by simp [D, PaperGSVD.rank_def]
  have hritz := ggkbGSVD_ritz_convergence D rfl b hnb hB hSc.1 hSc.2.1 hSc.2.2.1 hS_anti
    0 hq12 h1r (by simp [D, PaperGSVD.rank_def]; norm_num)
    (by simp [D, PaperGSVD.rank_def])
    (fun j hj ↦ absurd hj (Nat.not_lt_zero _))
    (by simp [D, b, dotProduct, Matrix.one_apply])
  have hfilt : (Finset.univ.filter (fun j : Fin 2 ↦ j.1 < (0 : Fin 2).1)) = ∅ := by simp
  have hb1 := hritz.2.1; have hb2 := hritz.2.2
  rw [hfilt, Finset.prod_empty, one_mul] at hb1 hb2
  exact ⟨D, S.U, S.V, S.s, Nat.lt_of_le_of_lt (Nat.zero_le _) h1r, h1r,
    by simp [D, PaperGSVD.rank_def], rfl, rfl, rfl, hkt, hnb, hB, hSc.1, hSc.2.1, hSc.2.2.1,
    hS_anti, hritz.1, hb1, hb2⟩

/-- **Erratum Witness for Eq. (2.3)**: exhibits `m = n = p = 2`, `A = 0`,
`L = Matrix.of ![![0, 0], ![1, 0]]`, and `D : PaperGSVD A L` with `D.rank = 1`, `D.q₃ = 1`,
`D.P_L = 1`, where column `i = 1` (1-based `r + 1`) satisfies `Lᵀ *ᵥ col D.P_L 1 ≠ 0`,
refuting the paper's claim `Lᵀ p_{L,i} = 0` for `i = r+1..n`. -/
theorem erratum_trivial_pL_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
    ∃ D : PaperGSVD A L,
      D.rank = 1 ∧ D.q₃ = 1 ∧ D.P_L = 1 ∧
        Lᵀ *ᵥ (fun r ↦ D.P_L r ⟨1, by decide⟩) ≠ 0 := by
  intro A L
  let K := Matrix.stackRows A L
  let u : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![0], ![0], ![0], ![1]]
  let v : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  have hK_eq : K = u * v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, Matrix.stackRows_apply, A, L, u, v]
  have hrank : K.rank = 1 := by
    refine le_antisymm ?_ ?_
    · rw [hK_eq]; exact (Matrix.rank_mul_le_right u v).trans (Matrix.rank_le_height v)
    · let ul : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![0, 0, 0, 1]]
      let vr : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
      have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = ul * K * vr := by
        ext i j; fin_cases i; fin_cases j
        simp [ul, K, A, L, vr, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_four, Fin.sum_univ_two, Matrix.stackRows_apply]
      calc 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by simp [Matrix.rank_one]
        _ = (ul * K * vr).rank := by rw [← h1]
        _ ≤ (ul * K).rank := Matrix.rank_mul_le_left _ _
        _ ≤ K.rank := Matrix.rank_mul_le_right _ _
  let D : PaperGSVD A L := {
    q₁ := 0, q₂ := 0, q₃ := 1, rank_eq := by simpa [K] using hrank,
    le_n := by decide, le_m := by decide, le_p := by decide,
    cMid := Fin.elim0, sMid := Fin.elim0, P_A := 1, P_L := 1, X := 1,
    P_A_mem_orth := one_mem _, P_L_mem_orth := one_mem _, X_isUnit := isUnit_one,
    mid_spec := fun i ↦ i.elim0, cMid_anti := fun i ↦ i.elim0, sMid_mono := fun i ↦ i.elim0,
    A_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, factorCA_apply, sigmaA_apply],
    L_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [L, factorSL_apply, sigmaL_apply] }
  refine ⟨D, rfl, rfl, rfl, fun h0 ↦ ?_⟩
  have h1 := congrFun h0 0; simp [D, L, Matrix.mulVec, dotProduct, Matrix.one_apply] at h1

/-- **Erratum Witness for Eq. (4.8) (`\label{lem:deg}`)**: exhibits `m = n = p = 2`,
`A = Matrix.diagonal ![1, 1/2]`, `L = Matrix.diagonal ![0, Real.sqrt (3/4)]`, `b = ![1, 0]`,
and `D : PaperGSVD A L` with `l = 2` distinct positive cosine values (`1` and `1/2`), yet
`Module.finrank ℝ (Module.End.krylovSubmodule (A * M.pinv * Aᵀ).mulVecLin b) = 1 ≠ 2` and
`sInf {k | ∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree ≤ k ∧ (aeval (A * M.pinv * Aᵀ) p) *ᵥ b = 0} = 1`,
refuting `deg_{A M^\dag A^\top}(b) = l` in place of `= s`. -/
theorem erratum_lem_deg_rhs_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ)]
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, Real.sqrt (3 / 4)]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Aᵀ * A + Lᵀ * L
    let b : Fin 2 → ℝ := ![1, 0]
    ∃ D : PaperGSVD A L,
      D.rank = 2 ∧ D.q₁ = 1 ∧ D.q₂ = 1 ∧
        (∀ i : Fin D.rank, 0 < gsvdCos D.rank D.q₁ D.q₂ D.cMid i) ∧
        (∀ (h0 : 0 < D.rank) (h1 : 1 < D.rank),
          gsvdCos D.rank D.q₁ D.q₂ D.cMid ⟨0, h0⟩ ≠ gsvdCos D.rank D.q₁ D.q₂ D.cMid ⟨1, h1⟩) ∧
        Module.finrank ℝ (Module.End.krylovSubmodule (A * M.pinv * Aᵀ).mulVecLin b) = 1 ∧
        sInf {k : ℕ | ∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree ≤ k ∧
          (aeval (A * M.pinv * Aᵀ) p) *ᵥ b = 0} = 1 := by
  intro A L M b
  have hM_one : M = 1 := by
    rw [show M = Aᵀ * A + Lᵀ * L from rfl, Matrix.diagonal_transpose, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j
    · simp
    · simp
    · simp
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Fin.mk_one]
      rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have hrank : (Matrix.stackRows A L).rank = 2 := by
    refine rank_of_gram_one ?_
    rw [Matrix.transpose_stackRows_mul_stackRows]; exact hM_one
  let D : PaperGSVD A L := {
    q₁ := 1, q₂ := 1, q₃ := 0, rank_eq := hrank,
    le_n := by decide, le_m := by decide, le_p := by decide,
    cMid := ![1 / 2], sMid := ![Real.sqrt (3 / 4)], P_A := 1, P_L := 1, X := 1,
    P_A_mem_orth := one_mem _, P_L_mem_orth := one_mem _, X_isUnit := isUnit_one,
    mid_spec := fun i ↦ by
      fin_cases i; dsimp
      exact ⟨by norm_num, by norm_num, Real.sqrt_pos.mpr (by norm_num),
        by rw [Real.sqrt_lt' (by norm_num)]; norm_num,
        by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩,
    cMid_anti := fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl,
    sMid_mono := fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl,
    A_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, factorCA_apply, sigmaA_apply],
    L_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [L, factorSL_apply, sigmaL_apply] }
  have hS : A * M.pinv * Aᵀ = Matrix.diagonal ![1, (1 / 4 : ℝ)] := by
    rw [hM_one, Matrix.pinv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Matrix.diagonal_apply];
      norm_num
  have hSb : (A * M.pinv * Aᵀ) *ᵥ b = b := by
    rw [hS]; ext i; fin_cases i <;> simp [b, Matrix.mulVec_diagonal]
  have hpow : ∀ n : ℕ, ((A * M.pinv * Aᵀ).mulVecLin ^ n) b = b := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih]; exact hSb
  have hkryl : Module.End.krylovSubmodule (A * M.pinv * Aᵀ).mulVecLin b = ℝ ∙ b := by
    rw [Module.End.krylovSubmodule_def]; apply le_antisymm
    · refine Submodule.span_le.mpr ?_; rintro x ⟨n, rfl⟩
      dsimp only; rw [hpow n]; exact Submodule.subset_span (Set.mem_singleton b)
    · refine Submodule.span_le.mpr ?_; rintro x rfl
      exact Submodule.subset_span ⟨0, by simp⟩
  have hb_ne : b ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [b] at this
  have hdeg1 : sInf {k : ℕ | ∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree ≤ k ∧
      (aeval (A * M.pinv * Aᵀ) p) *ᵥ b = 0} = 1 := by
    refine le_antisymm (Nat.sInf_le ⟨X - 1, X_sub_C_ne_zero 1, natDegree_X_sub_C_le 1, by
      simp [map_sub, Matrix.sub_mulVec, hSb]⟩) (le_csInf ⟨1, X - 1, X_sub_C_ne_zero 1,
        natDegree_X_sub_C_le 1, by simp [map_sub, Matrix.sub_mulVec, hSb]⟩ ?_)
    rintro k ⟨p, hp0, hpk, hpb⟩
    by_contra hk0; have hk_eq : k = 0 := by omega
    rw [hk_eq, Nat.le_zero, Polynomial.natDegree_eq_zero] at hpk; rcases hpk with ⟨a, rfl⟩
    have ha0 : a ≠ 0 := fun h ↦ hp0 (by simp [h])
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_eq_zero] at hpb
    exact hb_ne (hpb.resolve_left ha0)
  refine ⟨D, rfl, rfl, rfl, fun i ↦ by fin_cases i <;> norm_num [D, gsvdCos_def],
    fun _ _ ↦ by norm_num [D, gsvdCos_def], ?_, hdeg1⟩
  rw [hkryl, finrank_span_singleton hb_ne]

/-- **Erratum Witness for Eq. (5.11)**: exhibits `j = 1, k = 3, t = 2`, showing that the
paper's Chebyshev formula with exponent `k` gives `((t + √(t^2 - 1))^k + (t + √(t^2 - 1))⁻¹^k)/2`
distinct from `(Polynomial.Chebyshev.T ℝ j).eval t`. -/
theorem erratum_thm_conv_chebyshev_exponent_counterexample :
    ((2 + Real.sqrt (2 ^ 2 - 1)) ^ 3 + (2 + Real.sqrt (2 ^ 2 - 1))⁻¹ ^ 3) / 2 ≠
      (Polynomial.Chebyshev.T ℝ (1 : ℤ)).eval 2 := by
  have hsq : Real.sqrt (2 ^ 2 - 1) ^ 2 = 3 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hpos : 0 < Real.sqrt (2 ^ 2 - 1) := Real.sqrt_pos.mpr (by norm_num)
  have hgt1 : 3 < 2 + Real.sqrt (2 ^ 2 - 1) := by nlinarith
  have h27 : (27 : ℝ) < (2 + Real.sqrt (2 ^ 2 - 1)) ^ 3 :=
    calc (27 : ℝ) = 3 ^ 3 := by norm_num
      _ < (2 + Real.sqrt (2 ^ 2 - 1)) ^ 3 := pow_lt_pow_left₀ hgt1 (by norm_num) (by norm_num)
  have hinv_nn : 0 ≤ (2 + Real.sqrt (2 ^ 2 - 1))⁻¹ ^ 3 :=
    pow_nonneg (inv_nonneg.mpr (by linarith)) 3
  have hcheb : (Polynomial.Chebyshev.T ℝ (1 : ℤ)).eval 2 = 2 := by
    simp [Polynomial.Chebyshev.T_one]
  rw [hcheb]
  exact ne_of_gt ((lt_div_iff₀ (by norm_num)).mpr
    ((by norm_num : (2 : ℝ) * 2 < 27).trans (lt_add_of_lt_of_nonneg h27 hinv_nn)))

end Papers.arxiv_2404_00655
