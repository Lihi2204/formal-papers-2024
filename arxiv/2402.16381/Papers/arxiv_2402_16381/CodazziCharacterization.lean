module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyes Aberaouze, Mohamed Boucetta,
   "Left-invariant Codazzi tensors and harmonic curvature on Lie groups endowed with a left
   invariant Lorentzian metric", arXiv:2402.16381, https://arxiv.org/abs/2402.16381. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16381.CodazziPreliminary

/-!
# Characterization of Non-Diagonal Lorentzian Codazzi Operators

Explicit solved Lie-bracket characterizations of `g`-self-adjoint Codazzi operators on a
finite-dimensional real Lorentzian Lie algebra across all three non-diagonal O'Neill normal-form
types (`{n-2, z\bar{z}}`, `{n, a2}` including its signed `ε ∈ {1, -1}` variant, and `{n, a3}`),
together with single-eigenspace specializations used in the harmonic-curvature classifications and
genuine counterexamples / obstructions for two misprints in the `{n, a3}` theorem statement, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_16381.isCodazziOp_zz_iff`: solved bracket characterization for Codazzi
  operators of type `{n-2, z\bar{z}}`.
* `Papers.arxiv_2402_16381.isCodazziOp_zz_single_iff`: single-eigenspace specialization of
  `isCodazziOp_zz_iff`.
* `Papers.arxiv_2402_16381.isCodazziOp_a2_iff`: solved bracket characterization for Codazzi
  operators of type `{n, a2}` (`ε = 1`).
* `Papers.arxiv_2402_16381.isCodazziOp_a2Signed_iff`: signed `ε ∈ {1, -1}` bracket
  characterization for Codazzi operators of type `{n, a2}`.
* `Papers.arxiv_2402_16381.isCodazziOp_a2_single_iff`: single-eigenspace specialization of
  `isCodazziOp_a2_iff` when `α ≠ a`.
* `Papers.arxiv_2402_16381.isCodazziOp_a2Signed_single_iff`: single-eigenspace specialization of
  `isCodazziOp_a2Signed_iff` when `α ≠ a`.
* `Papers.arxiv_2402_16381.not_isGSelfAdjoint_of_a3_typo`: algebraic obstruction showing no
  `g`-self-adjoint operator on `{e, f₀, eb}` can satisfy `A f₀ = f₀ + a • f₀` and
  `A eb = f₀ + a • eb`.
* `Papers.arxiv_2402_16381.isCodazziOp_a3_iff`: solved bracket characterization for Codazzi
  operators of type `{n, a3}` (with `2 * g ⁅u_i, v_j⁆ e` in the mixed `[u_i, f₀]` formula).
* `Papers.arxiv_2402_16381.isCodazziOp_a3_single_iff`: single-eigenspace specialization of
  `isCodazziOp_a3_iff` when `α ≠ a`.
* `Papers.arxiv_2402_16381.counterexample_thm_maina3_item5_typo`: concrete 5-dimensional
  nilpotent Lorentzian Lie algebra satisfying `IsLorentzianBilin`, `IsA3EigenspaceDecomp`, and
  `IsCodazziOp`, on which the literal `2 * g ⁅u_i, v_j⁆ eb` formula fails (`0 ≠ -2`).

## Source correspondence

* `main.tex` (`arXiv:2402.16381v1`), Section 3: Theorems
  `\ref{mainzz}` (`main.tex:605–756`), `\ref{maina2}` (`main.tex:764–868`), and `\ref{maina3}`
  (`main.tex:876–1218`).

## Formalization Notes

* In `main.tex:876` (Theorem `\ref{maina3}` preamble), `A(f) = f + af` is a typographical slip for
  `A(f) = e + af` (cf. `main.tex:339`, `375`, `502`); `not_isGSelfAdjoint_of_a3_typo` proves no
  `g`-self-adjoint operator can satisfy `A(f) = f + af` and `A(\bar{e}) = f + a\bar{e}` when
  `g(f, \bar{e}) = 0` and `g(f, f) = 1`.
* In `main.tex:954–955` (Theorem `\ref{maina3}`, item 5, second equation), the term
  `2 \langle [u_i, v_j], \bar{e} \rangle` is a misprint for `2 \langle [u_i, v_j], e \rangle`, as
  derived in the proof (`main.tex:1182`, `1208–1209`, where `R = \langle [u_i, v_j], e \rangle`
  and `U = -a_i (a_i S + 2 R) / (\alpha_j - \alpha_i)^2`). `isCodazziOp_a3_iff` proves the sharp
  repaired equivalence, and `counterexample_thm_maina3_item5_typo` exhibits a 5-dimensional
  Lorentzian Codazzi operator refuting the literal `\bar{e}` formula.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16381

/-! ### 1. Solved Characterization for Type `{n-2, z\bar{z}}` -/

section MainZZ

private theorem zz_lh_solve {a α_i b X Y Z T U : ℝ} (hb : b ≠ 0) :
    ((α_i - a) * U + b * T + b * X = 0 ∧
      2 * (a - α_i) * X - 3 * b * Y + b * Z - b * U = 0 ∧
      2 * (a - α_i) * T + 3 * b * Z - b * Y - b * U = 0 ∧
      2 * b * X + (a - α_i) * Y + (a - α_i) * Z + (α_i - a) * U = 0 ∧
      (a - α_i) * Z - 2 * b * T + (a - α_i) * Y + (a - α_i) * U = 0) ↔
    (X = ((a - α_i) / (2 * b)) * U ∧
      T = ((a - α_i) / (2 * b)) * U ∧
      Y = (((a - α_i) ^ 2 - b ^ 2) / (4 * b ^ 2)) * U ∧
      Z = -((((a - α_i) ^ 2 - b ^ 2) / (4 * b ^ 2)) * U)) := by
  have hpos : 0 < (a - α_i) ^ 2 + b ^ 2 := by
    nlinarith [sq_pos_of_ne_zero hb, sq_nonneg (a - α_i)]
  have hb2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  have hb4 : 4 * b ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)
  refine ⟨fun ⟨e5, e6, e7, e8, e9⟩ ↦ ?_, fun ⟨hX, hT, hY, hZ⟩ ↦ ?_⟩
  · have hXT : X = T := by
      have hlin : 2 * ((a - α_i) ^ 2 + b ^ 2) * (X - T) = 0 := by
        linear_combination b * (e8 + e9) + (a - α_i) * (e6 - e7)
      have h0 := (mul_eq_zero.mp hlin).resolve_left (by linarith)
      linarith
    have hZ : Z = -Y := by
      have hlin : 2 * ((a - α_i) ^ 2 + b ^ 2) * (Y + Z) = 0 := by
        linear_combination (a - α_i) * (e8 + e9) - b * (e6 - e7)
      have h0 := (mul_eq_zero.mp hlin).resolve_left (by linarith)
      linarith
    rw [← hXT] at e5
    rw [hZ] at e6
    have hX : X = ((a - α_i) / (2 * b)) * U := by
      rw [div_mul_eq_mul_div, eq_div_iff hb2]
      linear_combination e5
    have hY : Y = (((a - α_i) ^ 2 - b ^ 2) / (4 * b ^ 2)) * U := by
      rw [div_mul_eq_mul_div, eq_div_iff hb4]
      linear_combination -b * e6 + (a - α_i) * e5
    exact ⟨hX, hXT.symm.trans hX, hY, hZ.trans (congrArg Neg.neg hY)⟩
  · subst hX; subst hT; subst hY; subst hZ
    exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring,
      by field_simp; ring, by field_simp; ring⟩

private theorem zz_hl_same_solve {a α_i b X Y P₁ P₂ Q₁ Q₂ : ℝ} (hb : b ≠ 0) :
    ((2 * a - α_i - α_i) * X - 2 * b * Y + (α_i - α_i) * (-P₁) + (α_i - α_i) * (-P₂) = 0 ∧
      2 * b * X + (2 * a - α_i - α_i) * Y + (α_i - α_i) * (-Q₁) + (α_i - α_i) * (-Q₂) = 0 ∧
      (2 * α_i - α_i - a) * (-P₁) + b * (-Q₁) + (a - α_i) * P₂ - b * Q₂ +
        (a - α_i) * X - b * Y = 0 ∧
      (2 * α_i - α_i - a) * (-Q₁) - b * (-P₁) + (a - α_i) * Q₂ + b * P₂ +
        (a - α_i) * Y + b * X = 0) ↔
    (X = 0 ∧ Y = 0 ∧ P₁ = -P₂ ∧ Q₁ = -Q₂) := by
  have hpos : 0 < (a - α_i) ^ 2 + b ^ 2 := by
    nlinarith [sq_pos_of_ne_zero hb, sq_nonneg (a - α_i)]
  refine ⟨fun ⟨e1, e2, e3, e4⟩ ↦ ?_, fun ⟨hX, hY, hP, hQ⟩ ↦ ?_⟩
  · have hX : X = 0 := by
      have hlin : 2 * ((a - α_i) ^ 2 + b ^ 2) * X = 0 := by
        linear_combination (a - α_i) * e1 + b * e2
      exact (mul_eq_zero.mp hlin).resolve_left (by linarith)
    have hY : Y = 0 := by
      have hlin : 2 * ((a - α_i) ^ 2 + b ^ 2) * Y = 0 := by
        linear_combination -b * e1 + (a - α_i) * e2
      exact (mul_eq_zero.mp hlin).resolve_left (by linarith)
    rw [hX, hY] at e3 e4
    have hP : P₁ + P₂ = 0 := by
      have hlin : ((a - α_i) ^ 2 + b ^ 2) * (P₁ + P₂) = 0 := by
        linear_combination (a - α_i) * e3 + b * e4
      exact (mul_eq_zero.mp hlin).resolve_left (by linarith)
    have hQ : Q₁ + Q₂ = 0 := by
      have hlin : ((a - α_i) ^ 2 + b ^ 2) * (Q₁ + Q₂) = 0 := by
        linear_combination -b * e3 + (a - α_i) * e4
      exact (mul_eq_zero.mp hlin).resolve_left (by linarith)
    exact ⟨hX, hY, by linarith, by linarith⟩
  · subst hX; subst hY; subst hP; subst hQ
    exact ⟨by ring, by ring, by ring, by ring⟩

private theorem zz_hl_ne_forward {a b α_i α_j X Y Z T U V : ℝ} (hd : α_i - α_j ≠ 0)
    (e1 : (2 * a - α_i - α_j) * X - 2 * b * Y + (α_j - α_i) * Z + (α_j - α_i) * U = 0)
    (e2 : 2 * b * X + (2 * a - α_i - α_j) * Y + (α_j - α_i) * T + (α_j - α_i) * V = 0)
    (e3 : (2 * α_j - α_i - a) * Z + b * T + (a - α_i) * (-U) - b * (-V) +
      (a - α_i) * X - b * Y = 0)
    (e4 : (2 * α_j - α_i - a) * T - b * Z + (a - α_i) * (-V) + b * (-U) +
      (a - α_i) * Y + b * X = 0) :
    Z = (1 / (α_i - α_j) ^ 2) * (((b ^ 2 - (a - α_i) ^ 2) * X) + 2 * b * (a - α_i) * Y) ∧
    T = (1 / (α_i - α_j) ^ 2) * (-2 * b * (a - α_i) * X + (b ^ 2 - (a - α_i) ^ 2) * Y) := by
  have hd2 : (α_i - α_j) ^ 2 ≠ 0 := pow_ne_zero 2 hd
  refine ⟨?_, ?_⟩
  · rw [one_div_mul_eq_div, eq_div_iff hd2]
    linear_combination -((α_i - α_j) * e3 - (a - α_i) * e1 + b * e2) / 2
  · rw [one_div_mul_eq_div, eq_div_iff hd2]
    linear_combination -((α_i - α_j) * e4 - (a - α_i) * e2 - b * e1) / 2

private theorem zz_hl_ne_backward {a b α_i α_j X Y Z T U V : ℝ} (hd : α_i - α_j ≠ 0)
    (hZ : Z = (1 / (α_i - α_j) ^ 2) * (((b ^ 2 - (a - α_i) ^ 2) * X) + 2 * b * (a - α_i) * Y))
    (hT : T = (1 / (α_i - α_j) ^ 2) * (-2 * b * (a - α_i) * X + (b ^ 2 - (a - α_i) ^ 2) * Y))
    (hU : U = (1 / (α_j - α_i) ^ 2) *
      (((b ^ 2 - (a - α_j) ^ 2) * (-X)) + 2 * b * (a - α_j) * (-Y)))
    (hV : V = (1 / (α_j - α_i) ^ 2) *
      (-2 * b * (a - α_j) * (-X) + (b ^ 2 - (a - α_j) ^ 2) * (-Y))) :
    (2 * a - α_i - α_j) * X - 2 * b * Y + (α_j - α_i) * Z + (α_j - α_i) * U = 0 ∧
    2 * b * X + (2 * a - α_i - α_j) * Y + (α_j - α_i) * T + (α_j - α_i) * V = 0 ∧
    (2 * α_j - α_i - a) * Z + b * T + (a - α_i) * (-U) - b * (-V) +
      (a - α_i) * X - b * Y = 0 ∧
    (2 * α_j - α_i - a) * T - b * Z + (a - α_i) * (-V) + b * (-U) +
      (a - α_i) * Y + b * X = 0 := by
  have hd' : α_j - α_i ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hd))
  subst hZ; subst hT; subst hU; subst hV
  exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Explicit solved Lie-bracket characterization of a `g`-self-adjoint Codazzi operator `A` of
type `{n-2, z\bar{z}}` (`A e = a • e - b • eb`, `A eb = b • e + a • eb`, `b ≠ 0`) on a
finite-dimensional real Lorentzian Lie algebra `(L, g)`. -/
theorem isCodazziOp_zz_iff [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) {A : L →ₗ[ℝ] L} {ι : Type*} {H : ι → Submodule ℝ L}
    {e eb : L} {α : ι → ℝ} {a b : ℝ} (hD : IsZZEigenspaceDecomp g A H e eb α a b) :
    IsCodazziOp g hg.nondegenerate A ↔
      (∀ i j, i ≠ j → ∀ u ∈ H i, ∀ v ∈ H i, ∀ w ∈ H j,
        g ⁅u, v⁆ w = 0 ∧ g ⁅w, u⁆ v + g ⁅w, v⁆ u = 0) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u_i ∈ H i, ∀ u_j ∈ H j, ∀ u_k ∈ H k,
        (α i - α j) ^ 2 * g ⁅u_j, u_k⁆ u_i + (α j - α k) ^ 2 * g ⁅u_j, u_i⁆ u_k = 0) ∧
      (∀ x ∈ Submodule.span ℝ {e, eb}, ∀ y ∈ Submodule.span ℝ {e, eb}, ⁅x, y⁆ ∈ ⨆ i, H i) ∧
      (∀ i, ∀ u_i ∈ H i, ∀ v_i ∈ H i,
        g ⁅u_i, v_i⁆ e = 0 ∧ g ⁅u_i, v_i⁆ eb = 0 ∧
        g ⁅e, u_i⁆ v_i = -g ⁅e, v_i⁆ u_i ∧ g ⁅eb, u_i⁆ v_i = -g ⁅eb, v_i⁆ u_i ∧
        g ⁅e, u_i⁆ e = ((a - α i) / (2 * b)) * g ⁅e, eb⁆ u_i ∧
        g ⁅eb, u_i⁆ eb = ((a - α i) / (2 * b)) * g ⁅e, eb⁆ u_i ∧
        g ⁅e, u_i⁆ eb = (((a - α i) ^ 2 - b ^ 2) / (4 * b ^ 2)) * g ⁅e, eb⁆ u_i ∧
        g ⁅eb, u_i⁆ e = -((((a - α i) ^ 2 - b ^ 2) / (4 * b ^ 2)) * g ⁅e, eb⁆ u_i)) ∧
      (∀ i j, i ≠ j → ∀ u_i ∈ H i, ∀ v_j ∈ H j,
        g ⁅u_i, e⁆ v_j = (1 / (α i - α j) ^ 2) *
          ((b ^ 2 - (a - α i) ^ 2) * g ⁅u_i, v_j⁆ e +
            2 * b * (a - α i) * g ⁅u_i, v_j⁆ eb) ∧
        g ⁅u_i, eb⁆ v_j = (1 / (α i - α j) ^ 2) *
          (-2 * b * (a - α i) * g ⁅u_i, v_j⁆ e +
            (b ^ 2 - (a - α i) ^ 2) * g ⁅u_i, v_j⁆ eb)) := by
  have hD' := hD
  rw [isZZEigenspaceDecomp_iff] at hD'
  rcases hD' with ⟨_, hb, hα, _⟩
  rw [isCodazziOp_zz_prelim_iff hg hD]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hhl, hlh⟩
    refine ⟨fun i u_i hu_i v_i hv_i ↦ ?_, fun i j hij u_i hu_i v_j hv_j ↦ ?_⟩
    · have hs := hhl i i u_i hu_i v_i hv_i
      rw [← lie_skew u_i e, ← lie_skew v_i e, ← lie_skew u_i eb, ← lie_skew v_i eb] at hs
      simp only [map_neg, LinearMap.neg_apply] at hs
      obtain ⟨h1, h2, h3, h4⟩ := (zz_hl_same_solve hb).mp hs
      obtain ⟨h5, h6, h7, h8⟩ := (zz_lh_solve hb).mp (hlh i u_i hu_i)
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    · have hs := hhl i j u_i hu_i v_j hv_j
      rw [← lie_skew e v_j, ← lie_skew eb v_j] at hs
      simp only [map_neg, LinearMap.neg_apply] at hs
      exact zz_hl_ne_forward (sub_ne_zero.mpr (hα.ne hij)) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  · rintro ⟨h4, h5⟩
    refine ⟨fun i j u_i hu_i v_j hv_j ↦ ?_, fun i u_i hu_i ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij
        obtain ⟨c1, c2, c3, c4, _⟩ := h4 i u_i hu_i v_j hv_j
        rw [← lie_skew u_i e, ← lie_skew v_j e, ← lie_skew u_i eb, ← lie_skew v_j eb]
        simp only [map_neg, LinearMap.neg_apply]
        exact (zz_hl_same_solve hb).mpr ⟨c1, c2, c3, c4⟩
      · obtain ⟨hZ, hT⟩ := h5 i j hij u_i hu_i v_j hv_j
        obtain ⟨hU, hV⟩ := h5 j i (Ne.symm hij) v_j hv_j u_i hu_i
        rw [← lie_skew v_j u_i] at hU hV
        simp only [map_neg, LinearMap.neg_apply] at hU hV
        rw [← lie_skew e v_j, ← lie_skew eb v_j]
        simp only [map_neg, LinearMap.neg_apply]
        exact zz_hl_ne_backward (sub_ne_zero.mpr (hα.ne hij)) hZ hT hU hV
    · obtain ⟨_, _, _, _, c5, c6, c7, c8⟩ := h4 i u_i hu_i u_i hu_i
      exact (zz_lh_solve hb).mpr ⟨c5, c6, c7, c8⟩

/-- Single-eigenspace specialization of `isCodazziOp_zz_iff`: when `L = H ⊕ span ℝ {e, eb}` with
`A|_H = α • id`, `A` is a Codazzi operator if and only if `⁅e, eb⁆ ∈ H`, `H` is a Lie subalgebra
of `L`, `ad e` and `ad eb` have `g`-skew-symmetric projections to `H`, and the null components of
`⁅e, u⁆` and `⁅eb, u⁆` are given by the rational `(a - α, b)` multiples of `g ⁅e, eb⁆ u`. -/
theorem isCodazziOp_zz_single_iff [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) {A : L →ₗ[ℝ] L} {H : Submodule ℝ L}
    {e eb : L} {α a b : ℝ}
    (hD : IsZZEigenspaceDecomp g A (fun _ : Unit ↦ H) e eb (fun _ : Unit ↦ α) a b) :
    IsCodazziOp g hg.nondegenerate A ↔
      ⁅e, eb⁆ ∈ H ∧
      (∀ u ∈ H, ∀ v ∈ H, ⁅u, v⁆ ∈ H) ∧
      (∀ u ∈ H, ∀ v ∈ H, g ⁅e, u⁆ v = -g ⁅e, v⁆ u ∧ g ⁅eb, u⁆ v = -g ⁅eb, v⁆ u) ∧
      (∀ u ∈ H,
        g ⁅e, u⁆ e = ((a - α) / (2 * b)) * g ⁅e, eb⁆ u ∧
        g ⁅eb, u⁆ eb = ((a - α) / (2 * b)) * g ⁅e, eb⁆ u ∧
        g ⁅e, u⁆ eb = (((a - α) ^ 2 - b ^ 2) / (4 * b ^ 2)) * g ⁅e, eb⁆ u ∧
        g ⁅eb, u⁆ e = -((((a - α) ^ 2 - b ^ 2) / (4 * b ^ 2)) * g ⁅e, eb⁆ u)) := by
  have hmem (x : L) : x ∈ H ↔ g x e = 0 ∧ g x eb = 0 := by
    simpa only [ciSup_const] using hD.mem_iSup_iff hg.symm x
  rw [isCodazziOp_zz_iff hg hD, hD.lie_span_subset_iSup_iff hg.symm, ← hmem ⁅e, eb⁆]
  refine ⟨fun ⟨_, _, heeb, h4, _⟩ ↦ ⟨heeb, fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_,
      fun u hu ↦ ?_⟩,
    fun ⟨heeb, hsub, hskew, hnull⟩ ↦ ⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
      fun i j _ hij ↦ (hij (Subsingleton.elim i j)).elim, heeb, fun _ u hu v hv ↦ ?_,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩⟩
  · obtain ⟨h1, h2, _⟩ := h4 () u hu v hv
    exact (hmem ⁅u, v⁆).mpr ⟨h1, h2⟩
  · obtain ⟨_, _, h3, h4', _⟩ := h4 () u hu v hv
    exact ⟨h3, h4'⟩
  · obtain ⟨_, _, _, _, h5, h6, h7, h8⟩ := h4 () u hu u hu
    exact ⟨h5, h6, h7, h8⟩
  · obtain ⟨h1, h2⟩ := (hmem ⁅u, v⁆).mp (hsub u hu v hv)
    obtain ⟨h3, h4'⟩ := hskew u hu v hv
    obtain ⟨h5, h6, h7, h8⟩ := hnull u hu
    exact ⟨h1, h2, h3, h4', h5, h6, h7, h8⟩

end MainZZ

/-! ### 2. Solved Characterization for Type `{n, a2}` and Signed `ε = ±1` Variant -/

section MainA2

private theorem a2_lh_zero_solve {X Y Z T U : ℝ} :
    (0 * U + 2 * X = 0 ∧
      2 * 0 * X = 0 ∧
      3 * Z + 2 * 0 * T - Y - U = 0 ∧
      2 * X + 0 * Y + 0 * Z + 0 * U = 0 ∧
      0 * Z + 0 * Y + 0 * (-U) = 0) ↔
    (X = 0 ∧ U = 3 * Z - Y) :=
  ⟨fun ⟨e5, _, e7, _, _⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hX, hU⟩ ↦ ⟨by linarith, by ring, by linarith, by linarith, by ring⟩⟩

private theorem a2_lh_ne_solve {a α_i X Y Z T U : ℝ} (ha : a - α_i ≠ 0) :
    ((2 * α_i - 2 * a) * U + 2 * X = 0 ∧
      2 * (a - α_i) * X = 0 ∧
      3 * Z + 2 * (a - α_i) * T - Y - U = 0 ∧
      2 * X + (a - α_i) * Y + (a - α_i) * Z + (α_i - a) * U = 0 ∧
      (a - α_i) * Z + (a - α_i) * Y + (α_i - a) * (-U) = 0) ↔
    (X = 0 ∧ U = 0 ∧ -Z = Y ∧ T = (2 / (a - α_i)) * Y) := by
  refine ⟨fun ⟨e5, e6, e7, e8, _⟩ ↦ ?_, fun ⟨hX, hU, hZY, hT⟩ ↦ ?_⟩
  · have hX : X = 0 :=
      (mul_eq_zero.mp (show (a - α_i) * X = 0 by linarith)).resolve_left ha
    have hU : U = 0 :=
      (mul_eq_zero.mp (show (a - α_i) * U = 0 by linarith)).resolve_left ha
    have hZY : Z + Y = 0 :=
      (mul_eq_zero.mp (show (a - α_i) * (Z + Y) = 0 by linarith)).resolve_left ha
    have hT : T = (2 / (a - α_i)) * Y := by
      rw [div_mul_eq_mul_div, eq_div_iff ha]
      linarith
    exact ⟨hX, hU, by linarith, hT⟩
  · have hZ : Z = -Y := by linarith
    subst hX; subst hU; subst hZ; subst hT
    exact ⟨by ring, by ring, by field_simp; ring, by ring, by ring⟩

private theorem a2_hl_ne_forward {a α_i α_j X Y Z U V T : ℝ} (hd : α_i - α_j ≠ 0)
    (e1 : (2 * a - α_i - α_j) * Z + (α_j - α_i) * X + (α_j - α_i) * Y = 0)
    (e2 : 2 * Z + (2 * a - α_i - α_j) * T + (α_j - α_i) * U + (α_j - α_i) * V = 0)
    (e3 : (2 * α_j - α_i - a) * X + (a - α_i) * (-Y) + (a - α_i) * Z = 0)
    (e4 : -X - Y + (2 * α_j - α_i - a) * U + (a - α_i) * (-V) + (a - α_i) * T + Z = 0) :
    -X = ((a - α_i) ^ 2 / (α_i - α_j) ^ 2) * Z ∧
    -U = ((a - α_i) / (α_i - α_j) ^ 2) * (2 * Z + (a - α_i) * T) := by
  have hd2 : (α_i - α_j) ^ 2 ≠ 0 := pow_ne_zero 2 hd
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hd2]
    linear_combination ((α_i - α_j) * e3 - (a - α_i) * e1) / 2
  · rw [div_mul_eq_mul_div, eq_div_iff hd2]
    linear_combination ((α_i - α_j) * e4 - e1 - (a - α_i) * e2) / 2

private theorem a2_hl_ne_backward {a α_i α_j X Y Z U V T : ℝ} (hd : α_i - α_j ≠ 0)
    (hX : -X = ((a - α_i) ^ 2 / (α_i - α_j) ^ 2) * Z)
    (hU : -U = ((a - α_i) / (α_i - α_j) ^ 2) * (2 * Z + (a - α_i) * T))
    (hY : -Y = ((a - α_j) ^ 2 / (α_j - α_i) ^ 2) * (-Z))
    (hV : -V = ((a - α_j) / (α_j - α_i) ^ 2) * (2 * (-Z) + (a - α_j) * (-T))) :
    (2 * a - α_i - α_j) * Z + (α_j - α_i) * X + (α_j - α_i) * Y = 0 ∧
    2 * Z + (2 * a - α_i - α_j) * T + (α_j - α_i) * U + (α_j - α_i) * V = 0 ∧
    (2 * α_j - α_i - a) * X + (a - α_i) * (-Y) + (a - α_i) * Z = 0 ∧
    -X - Y + (2 * α_j - α_i - a) * U + (a - α_i) * (-V) + (a - α_i) * T + Z = 0 := by
  have hd' : α_j - α_i ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hd))
  have hX' : X = -(((a - α_i) ^ 2 / (α_i - α_j) ^ 2) * Z) := by linarith
  have hU' : U = -(((a - α_i) / (α_i - α_j) ^ 2) * (2 * Z + (a - α_i) * T)) := by linarith
  have hY' : Y = -(((a - α_j) ^ 2 / (α_j - α_i) ^ 2) * (-Z)) := by linarith
  have hV' : V = -(((a - α_j) / (α_j - α_i) ^ 2) * (2 * (-Z) + (a - α_j) * (-T))) := by linarith
  subst hX'; subst hU'; subst hY'; subst hV'
  exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Explicit solved Lie-bracket characterization of a `g`-self-adjoint Codazzi operator `A` of
type `{n, a2}` (`A e = a • e`, `A eb = e + a • eb`) on a finite-dimensional real Lorentzian Lie
algebra `(L, g)`. -/
theorem isCodazziOp_a2_iff [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) {A : L →ₗ[ℝ] L} {ι : Type*} {H : ι → Submodule ℝ L}
    {e eb : L} {α : ι → ℝ} {a : ℝ} (hD : IsA2EigenspaceDecomp g A H e eb α a) :
    IsCodazziOp g hg.nondegenerate A ↔
      (∀ i j, i ≠ j → ∀ u ∈ H i, ∀ v ∈ H i, ∀ w ∈ H j,
        g ⁅u, v⁆ w = 0 ∧ g ⁅w, u⁆ v + g ⁅w, v⁆ u = 0) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u_i ∈ H i, ∀ u_j ∈ H j, ∀ u_k ∈ H k,
        (α i - α j) ^ 2 * g ⁅u_j, u_k⁆ u_i + (α j - α k) ^ 2 * g ⁅u_j, u_i⁆ u_k = 0) ∧
      g ⁅e, eb⁆ e = 0 ∧
      (∀ i, ∀ u_i ∈ H i, ∀ v_i ∈ H i,
        (a - α i = 0 →
          g ⁅e, u_i⁆ e = 0 ∧ g ⁅u_i, v_i⁆ e = 0 ∧
          g ⁅e, eb⁆ u_i = 3 * g ⁅eb, u_i⁆ e - g ⁅e, u_i⁆ eb ∧
          g ⁅e, u_i⁆ v_i = -g ⁅e, v_i⁆ u_i) ∧
        (a - α i ≠ 0 →
          g ⁅e, u_i⁆ e = 0 ∧ g ⁅e, eb⁆ u_i = 0 ∧
          g ⁅u_i, v_i⁆ e = 0 ∧ g ⁅u_i, v_i⁆ eb = 0 ∧
          g ⁅u_i, eb⁆ e = -g ⁅u_i, e⁆ eb ∧
          g ⁅eb, u_i⁆ eb = (2 / (a - α i)) * g ⁅e, u_i⁆ eb ∧
          g ⁅e, u_i⁆ v_i = -g ⁅e, v_i⁆ u_i ∧
          g ⁅eb, u_i⁆ v_i = -g ⁅eb, v_i⁆ u_i)) ∧
      (∀ i j, i ≠ j → ∀ u_i ∈ H i, ∀ v_j ∈ H j,
        g ⁅e, u_i⁆ v_j = ((a - α i) ^ 2 / (α i - α j) ^ 2) * g ⁅u_i, v_j⁆ e ∧
        g ⁅eb, u_i⁆ v_j = ((a - α i) / (α i - α j) ^ 2) *
          (2 * g ⁅u_i, v_j⁆ e + (a - α i) * g ⁅u_i, v_j⁆ eb)) := by
  have hD' := hD
  rw [isA2EigenspaceDecomp_iff] at hD'
  rcases hD' with ⟨_, hα, _⟩
  rw [isCodazziOp_a2_prelim_iff hg hD]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hhl, hlh⟩
    refine ⟨fun i u_i hu_i v_i hv_i ↦ ⟨fun ha0 ↦ ?_, fun hane ↦ ?_⟩,
      fun i j hij u_i hu_i v_j hv_j ↦ ?_⟩
    · have hs := hhl i i u_i hu_i v_i hv_i
      have hl := hlh i u_i hu_i
      have hαa : α i = a := by linarith
      have h2aa : 2 * a - a - a = 0 := by ring
      simp only [hαa, sub_self, h2aa] at hs hl
      rw [← lie_skew eb e] at hl
      rw [← lie_skew u_i e, ← lie_skew v_i e] at hs
      simp only [map_neg, LinearMap.neg_apply] at hs hl
      obtain ⟨hX, hU⟩ := a2_lh_zero_solve.mp hl
      exact ⟨hX, by linarith [hs.2.1], hU, by linarith [hs.2.1, hs.2.2.2]⟩
    · have hs := hhl i i u_i hu_i v_i hv_i
      have hl := hlh i u_i hu_i
      rw [← lie_skew eb e] at hl
      rw [← lie_skew u_i e, ← lie_skew v_i e, ← lie_skew u_i eb, ← lie_skew v_i eb] at hs
      simp only [map_neg, LinearMap.neg_apply] at hs hl
      obtain ⟨hX, hU, hZY, hT⟩ := (a2_lh_ne_solve hane).mp hl
      have huv_e : g ⁅u_i, v_i⁆ e = 0 :=
        (mul_eq_zero.mp (show (a - α i) * g ⁅u_i, v_i⁆ e = 0 by linarith [hs.1])).resolve_left hane
      have huv_eb : g ⁅u_i, v_i⁆ eb = 0 :=
        (mul_eq_zero.mp (show (a - α i) * g ⁅u_i, v_i⁆ eb = 0 by
          linarith [hs.2.1, huv_e])).resolve_left hane
      have hskew_e : g ⁅e, u_i⁆ v_i + g ⁅e, v_i⁆ u_i = 0 :=
        (mul_eq_zero.mp (show (a - α i) * (g ⁅e, u_i⁆ v_i + g ⁅e, v_i⁆ u_i) = 0 by
          linarith [hs.2.2.1, huv_e])).resolve_left hane
      have hskew_eb : g ⁅eb, u_i⁆ v_i + g ⁅eb, v_i⁆ u_i = 0 :=
        (mul_eq_zero.mp (show (a - α i) * (g ⁅eb, u_i⁆ v_i + g ⁅eb, v_i⁆ u_i) = 0 by
          linarith [hs.2.2.2, huv_e, huv_eb, hskew_e])).resolve_left hane
      have hZY' : g ⁅u_i, eb⁆ e = -g ⁅u_i, e⁆ eb := by
        rw [← lie_skew u_i eb, ← lie_skew u_i e]
        simp only [map_neg, LinearMap.neg_apply]
        linarith
      exact ⟨hX, hU, huv_e, huv_eb, hZY', hT, by linarith, by linarith⟩
    · have hs := hhl i j u_i hu_i v_j hv_j
      rw [← lie_skew e v_j, ← lie_skew eb v_j] at hs
      simp only [map_neg, LinearMap.neg_apply] at hs
      obtain ⟨hX, hU⟩ :=
        a2_hl_ne_forward (sub_ne_zero.mpr (hα.ne hij)) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
      rw [← lie_skew e u_i, ← lie_skew eb u_i]
      simp only [map_neg, LinearMap.neg_apply]
      exact ⟨hX, hU⟩
  · rintro ⟨h4, h5⟩
    refine ⟨fun i j u_i hu_i v_j hv_j ↦ ?_, fun i u_i hu_i ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij
        by_cases ha0 : a - α i = 0
        · obtain ⟨_, huv_e, _, hskew_e⟩ := (h4 i u_i hu_i v_j hv_j).1 ha0
          have hαa : α i = a := by linarith
          rw [← lie_skew u_i e, ← lie_skew v_j e]
          simp only [hαa, map_neg, LinearMap.neg_apply]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · obtain ⟨_, _, huv_e, huv_eb, _, _, hskew_e, hskew_eb⟩ :=
            (h4 i u_i hu_i v_j hv_j).2 ha0
          rw [← lie_skew u_i e, ← lie_skew v_j e, ← lie_skew u_i eb, ← lie_skew v_j eb]
          simp only [map_neg, LinearMap.neg_apply, huv_e, huv_eb, hskew_e, hskew_eb]
          exact ⟨by ring, by ring, by ring, by ring⟩
      · obtain ⟨hX, hU⟩ := h5 i j hij u_i hu_i v_j hv_j
        obtain ⟨hY, hV⟩ := h5 j i (Ne.symm hij) v_j hv_j u_i hu_i
        rw [← lie_skew e u_i, map_neg, LinearMap.neg_apply] at hX
        rw [← lie_skew eb u_i, map_neg, LinearMap.neg_apply] at hU
        rw [← lie_skew e v_j, ← lie_skew v_j u_i] at hY
        rw [← lie_skew eb v_j, ← lie_skew v_j u_i] at hV
        simp only [map_neg, LinearMap.neg_apply] at hY hV
        rw [← lie_skew e v_j, ← lie_skew eb v_j]
        simp only [map_neg, LinearMap.neg_apply]
        exact a2_hl_ne_backward (sub_ne_zero.mpr (hα.ne hij)) hX hU hY hV
    · by_cases ha0 : a - α i = 0
      · obtain ⟨hX, _, hU, _⟩ := (h4 i u_i hu_i u_i hu_i).1 ha0
        have hαa : α i = a := by linarith
        simp only [hαa, sub_self]
        rw [← lie_skew eb e, map_neg, LinearMap.neg_apply]
        exact a2_lh_zero_solve.mpr ⟨hX, hU⟩
      · obtain ⟨hX, hU, _, _, hZY', hT, _, _⟩ := (h4 i u_i hu_i u_i hu_i).2 ha0
        have hZY : -g ⁅eb, u_i⁆ e = g ⁅e, u_i⁆ eb := by
          rw [← lie_skew u_i eb, ← lie_skew u_i e] at hZY'
          simp only [map_neg, LinearMap.neg_apply] at hZY'
          linarith
        rw [← lie_skew eb e, map_neg, LinearMap.neg_apply]
        exact (a2_lh_ne_solve ha0).mpr ⟨hX, hU, hZY, hT⟩

/-- Signed `ε ∈ {1, -1}` Lie-bracket characterization of a `g`-self-adjoint Codazzi operator `A`
of type `{n, a2}` (`A e = a • e`, `A eb = ε • e + a • eb`) on a finite-dimensional real Lorentzian
Lie algebra `(L, g)`. -/
theorem isCodazziOp_a2Signed_iff [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) {A : L →ₗ[ℝ] L} {ι : Type*} {H : ι → Submodule ℝ L}
    {e eb : L} {α : ι → ℝ} {a ε : ℝ} (hD : IsA2SignedEigenspaceDecomp g A H e eb α a ε) :
    IsCodazziOp g hg.nondegenerate A ↔
      (∀ i j, i ≠ j → ∀ u ∈ H i, ∀ v ∈ H i, ∀ w ∈ H j,
        g ⁅u, v⁆ w = 0 ∧ g ⁅w, u⁆ v + g ⁅w, v⁆ u = 0) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u_i ∈ H i, ∀ u_j ∈ H j, ∀ u_k ∈ H k,
        (α i - α j) ^ 2 * g ⁅u_j, u_k⁆ u_i + (α j - α k) ^ 2 * g ⁅u_j, u_i⁆ u_k = 0) ∧
      g ⁅e, eb⁆ e = 0 ∧
      (∀ i, ∀ u_i ∈ H i, ∀ v_i ∈ H i,
        (a - α i = 0 →
          g ⁅e, u_i⁆ e = 0 ∧ g ⁅u_i, v_i⁆ e = 0 ∧
          g ⁅e, eb⁆ u_i = 3 * g ⁅eb, u_i⁆ e - g ⁅e, u_i⁆ eb ∧
          g ⁅e, u_i⁆ v_i = -g ⁅e, v_i⁆ u_i) ∧
        (a - α i ≠ 0 →
          g ⁅e, u_i⁆ e = 0 ∧ g ⁅e, eb⁆ u_i = 0 ∧
          g ⁅u_i, v_i⁆ e = 0 ∧ g ⁅u_i, v_i⁆ eb = 0 ∧
          g ⁅u_i, eb⁆ e = -g ⁅u_i, e⁆ eb ∧
          g ⁅eb, u_i⁆ eb = (2 * ε / (a - α i)) * g ⁅e, u_i⁆ eb ∧
          g ⁅e, u_i⁆ v_i = -g ⁅e, v_i⁆ u_i ∧
          g ⁅eb, u_i⁆ v_i = -g ⁅eb, v_i⁆ u_i)) ∧
      (∀ i j, i ≠ j → ∀ u_i ∈ H i, ∀ v_j ∈ H j,
        g ⁅e, u_i⁆ v_j = ((a - α i) ^ 2 / (α i - α j) ^ 2) * g ⁅u_i, v_j⁆ e ∧
        g ⁅eb, u_i⁆ v_j = ((a - α i) / (α i - α j) ^ 2) *
          (2 * ε * g ⁅u_i, v_j⁆ e + (a - α i) * g ⁅u_i, v_j⁆ eb)) := by
  rcases hD.to_a2_or_neg with ⟨rfl, hD1⟩ | ⟨rfl, hDneg⟩
  · simpa only [mul_one] using isCodazziOp_a2_iff hg hD1
  · rw [← isCodazziOp_neg_iff hg.nondegenerate A, isCodazziOp_a2_iff hg hDneg]
    have hsq1 (i j : ι) : (-α i - -α j) ^ 2 = (α i - α j) ^ 2 := by ring
    have hsq2 (i : ι) : (-a - -α i) ^ 2 = (a - α i) ^ 2 := by ring
    have hsub0 (i : ι) : (-a - -α i = 0) ↔ (a - α i = 0) :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hdiv (i : ι) : 2 / (-a - -α i) = 2 * (-1 : ℝ) / (a - α i) := by
      rw [show -a - -α i = -(a - α i) by ring, div_neg]
      ring
    have hmix (i j : ι) (R T : ℝ) :
        ((-a - -α i) / (α i - α j) ^ 2) * (2 * R + (-a - -α i) * T) =
          ((a - α i) / (α i - α j) ^ 2) * (2 * (-1 : ℝ) * R + (a - α i) * T) := by
      rw [show -a - -α i = -(a - α i) by ring, neg_div]
      ring
    simp only [Pi.neg_apply, hsq1, hsq2, hsub0, ne_eq, hdiv, hmix]

/-- Single-eigenspace specialization of `isCodazziOp_a2Signed_iff` when `α ≠ a`. -/
theorem isCodazziOp_a2Signed_single_iff [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) {A : L →ₗ[ℝ] L} {H : Submodule ℝ L}
    {e eb : L} {α a ε : ℝ} (hαa : α ≠ a)
    (hD : IsA2SignedEigenspaceDecomp g A (fun _ : Unit ↦ H) e eb (fun _ : Unit ↦ α) a ε) :
    IsCodazziOp g hg.nondegenerate A ↔
      g ⁅e, eb⁆ e = 0 ∧
      (∀ u ∈ H, ∀ v ∈ H, ⁅u, v⁆ ∈ H) ∧
      (∀ u ∈ H, ∀ v ∈ H, g ⁅e, u⁆ v = -g ⁅e, v⁆ u ∧ g ⁅eb, u⁆ v = -g ⁅eb, v⁆ u) ∧
      (∀ u ∈ H,
        g ⁅e, u⁆ e = 0 ∧ g ⁅e, eb⁆ u = 0 ∧
        g ⁅u, eb⁆ e = -g ⁅u, e⁆ eb ∧
        g ⁅eb, u⁆ eb = (2 * ε / (a - α)) * g ⁅e, u⁆ eb) := by
  have hane : a - α ≠ 0 := sub_ne_zero.mpr hαa.symm
  have hmem (x : L) : x ∈ H ↔ g x e = 0 ∧ g x eb = 0 := by
    simpa only [ciSup_const] using hD.mem_iSup_iff hg.symm x
  rw [isCodazziOp_a2Signed_iff hg hD]
  refine ⟨fun ⟨_, _, heeb, h4, _⟩ ↦ ⟨heeb, fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_,
      fun u hu ↦ ?_⟩,
    fun ⟨heeb, hsub, hskew, hnull⟩ ↦ ⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
      fun i j _ hij ↦ (hij (Subsingleton.elim i j)).elim, heeb,
      fun _ u hu v hv ↦ ⟨fun ha0 ↦ (hane ha0).elim, fun _ ↦ ?_⟩,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩⟩
  · obtain ⟨_, _, h1, h2, _⟩ := (h4 () u hu v hv).2 hane
    exact (hmem ⁅u, v⁆).mpr ⟨h1, h2⟩
  · obtain ⟨_, _, _, _, _, _, h3, h4'⟩ := (h4 () u hu v hv).2 hane
    exact ⟨h3, h4'⟩
  · obtain ⟨c1, c2, _, _, c5, c6, _⟩ := (h4 () u hu u hu).2 hane
    exact ⟨c1, c2, c5, c6⟩
  · obtain ⟨h1, h2⟩ := (hmem ⁅u, v⁆).mp (hsub u hu v hv)
    obtain ⟨h3, h4'⟩ := hskew u hu v hv
    obtain ⟨c1, c2, c5, c6⟩ := hnull u hu
    exact ⟨c1, c2, h1, h2, c5, c6, h3, h4'⟩

/-- Single-eigenspace specialization of `isCodazziOp_a2_iff` (`ε = 1`) when `α ≠ a`. -/
theorem isCodazziOp_a2_single_iff [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) {A : L →ₗ[ℝ] L} {H : Submodule ℝ L}
    {e eb : L} {α a : ℝ} (hαa : α ≠ a)
    (hD : IsA2EigenspaceDecomp g A (fun _ : Unit ↦ H) e eb (fun _ : Unit ↦ α) a) :
    IsCodazziOp g hg.nondegenerate A ↔
      g ⁅e, eb⁆ e = 0 ∧
      (∀ u ∈ H, ∀ v ∈ H, ⁅u, v⁆ ∈ H) ∧
      (∀ u ∈ H, ∀ v ∈ H, g ⁅e, u⁆ v = -g ⁅e, v⁆ u ∧ g ⁅eb, u⁆ v = -g ⁅eb, v⁆ u) ∧
      (∀ u ∈ H,
        g ⁅e, u⁆ e = 0 ∧ g ⁅e, eb⁆ u = 0 ∧
        g ⁅u, eb⁆ e = -g ⁅u, e⁆ eb ∧
        g ⁅eb, u⁆ eb = (2 / (a - α)) * g ⁅e, u⁆ eb) := by
  rw [isA2EigenspaceDecomp_def] at hD
  simpa only [mul_one] using isCodazziOp_a2Signed_single_iff hg hαa hD

end MainA2

/-! ### 3. Solved Characterization for Type `{n, a3}` -/

section MainA3

/-- Algebraic obstruction to the `A f₀ = f₀ + a • f₀` misprint: when `g f₀ eb = 0` and
`g f₀ f₀ = 1`, no `g`-self-adjoint linear map `A` can satisfy both `A f₀ = f₀ + a • f₀` and
`A eb = f₀ + a • eb`. -/
theorem not_isGSelfAdjoint_of_a3_typo {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : LinearMap.BilinForm ℝ V} {A : V →ₗ[ℝ] V} {f₀ eb : V} {a : ℝ}
    (hfeb : g f₀ eb = 0) (hff : g f₀ f₀ = 1)
    (hAf₀ : A f₀ = f₀ + a • f₀) (hAeb : A eb = f₀ + a • eb) :
    ¬ IsGSelfAdjoint g A := by
  intro hSA
  have h := hSA f₀ eb
  rw [hAf₀, hAeb] at h
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hfeb, hff] at h
  linarith

private theorem a3_rad_solve {c1 c2 c3 eb_f_e e_eb_f eb_f_f e_eb_eb e_f_eb : ℝ} :
    (c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧
      3 * e_eb_f - e_f_eb + (-eb_f_e) = 0 ∧
      2 * eb_f_f - (-e_eb_eb) = 0 ∧
      3 * eb_f_e - (-e_eb_f) + e_f_eb = 0) ↔
    (c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧
      eb_f_e = -2 * e_eb_f ∧
      eb_f_f = -(1 / 2) * e_eb_eb ∧
      e_f_eb = 5 * e_eb_f) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, by linarith, by linarith, by linarith⟩⟩

private theorem a3_lh_zero_solve {E X Y U V W P Q R F B T : ℝ} :
    (0 * F + 2 * E = 0 ∧
      0 * B - F + P + X = 0 ∧
      0 * T - B - U - Y + 2 * Q = 0 ∧
      2 * 0 * E = 0 ∧
      3 * P + 2 * 0 * Q - X - F = 0 ∧
      3 * V + 2 * 0 * W - R - T = 0 ∧
      2 * E + 0 * X + 0 * P + 0 * F = 0 ∧
      0 * P + 0 * X + 0 * F = 0 ∧
      2 * X + 0 * Y + 0 * U + 0 * (-B) = 0 ∧
      0 * U + 0 * Y - P + X + F + 0 * B = 0 ∧
      2 * Q + 0 * R - Y + U + 0 * V + 0 * T - B = 0 ∧
      2 * U + 0 * V + 0 * R + 0 * T = 0) ↔
    (E = 0 ∧ X = 0 ∧ U = 0 ∧ F = 0 ∧ P = 0 ∧
      -B - Y + 2 * Q = 0 ∧ 3 * V - R - T = 0) :=
  ⟨fun ⟨e7, e8, e9, _, e11, e12, _, _, e15, _, _, e18⟩ ↦
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith⟩,
    fun ⟨hE, hX, hU, hF, hP, hBYQ, hVRT⟩ ↦
      ⟨by linarith, by linarith, by linarith, by ring, by linarith, by linarith,
        by linarith, by ring, by linarith, by linarith, by linarith, by linarith⟩⟩

private theorem a3_lh_ne_solve {a α_i E X Y U V W P Q R F B T : ℝ} (ha : a - α_i ≠ 0) :
    ((2 * α_i - 2 * a) * F + 2 * E = 0 ∧
      (2 * α_i - 2 * a) * B - F + P + X = 0 ∧
      (2 * α_i - 2 * a) * T - B - U - Y + 2 * Q = 0 ∧
      2 * (a - α_i) * E = 0 ∧
      3 * P + 2 * (a - α_i) * Q - X - F = 0 ∧
      3 * V + 2 * (a - α_i) * W - R - T = 0 ∧
      2 * E + (a - α_i) * X + (a - α_i) * P + (α_i - a) * F = 0 ∧
      (a - α_i) * P + (a - α_i) * X + (a - α_i) * F = 0 ∧
      2 * X + (a - α_i) * Y + (a - α_i) * U + (a - α_i) * (-B) = 0 ∧
      (a - α_i) * U + (a - α_i) * Y - P + X + F + (a - α_i) * B = 0 ∧
      2 * Q + (a - α_i) * R - Y + U + (a - α_i) * V + (α_i - a) * T - B = 0 ∧
      2 * U + (a - α_i) * V + (a - α_i) * R + (a - α_i) * T = 0) ↔
    (F = 0 ∧ E = 0 ∧ B = 0 ∧
      X = ((a - α_i) ^ 2 / 3) * T ∧
      P = -(((a - α_i) ^ 2 / 3) * T) ∧
      Q = (2 * (a - α_i) / 3) * T ∧
      Y = (a - α_i) * ((a - α_i) * W + 2 * V - (2 / 3) * T) ∧
      U = -(a - α_i) * ((a - α_i) * W + 2 * V) ∧
      R = 2 * (a - α_i) * W + 3 * V - T) := by
  refine ⟨fun ⟨e7, e8, e9, e10, e11, e12, _, e14, e15, _, _, e18⟩ ↦ ?_,
    fun ⟨hF, hE, hB, hX, hP, hQ, hY, hU, hR⟩ ↦ ?_⟩
  · have hE : E = 0 :=
      (mul_eq_zero.mp (show (a - α_i) * E = 0 by linarith)).resolve_left ha
    have hF : F = 0 :=
      (mul_eq_zero.mp (show (a - α_i) * F = 0 by linarith)).resolve_left ha
    have hPX : P + X = 0 :=
      (mul_eq_zero.mp (show (a - α_i) * (P + X) = 0 by linarith)).resolve_left ha
    have hB : B = 0 :=
      (mul_eq_zero.mp (show (a - α_i) * B = 0 by linarith)).resolve_left ha
    have h2X : 2 * X = (a - α_i) * Q := by linarith
    have hYU : Y + U = -Q :=
      eq_neg_of_add_eq_zero_left <|
        (mul_eq_zero.mp (show (a - α_i) * (Y + U + Q) = 0 by linarith)).resolve_left ha
    have hQ : Q = (2 * (a - α_i) / 3) * T := by linarith
    have hX : X = ((a - α_i) ^ 2 / 3) * T := by
      have h : 2 * X = (a - α_i) * ((2 * (a - α_i) / 3) * T) := h2X.trans (by rw [hQ])
      linarith
    have hR : R = 2 * (a - α_i) * W + 3 * V - T := by linarith
    have hU : U = -(a - α_i) * ((a - α_i) * W + 2 * V) := by
      have h := e18
      rw [hR] at h
      linarith
    have hY : Y = (a - α_i) * ((a - α_i) * W + 2 * V - (2 / 3) * T) := by
      have h : Y = -Q - U := by linarith
      rw [h, hQ, hU]
      ring
    exact ⟨hF, hE, hB, hX, by linarith, hQ, hY, hU, hR⟩
  · subst hF; subst hE; subst hB; subst hX; subst hP; subst hQ; subst hY; subst hU; subst hR
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring, by ring, by ring⟩

private theorem a3_hl_ne_forward {a α_i α_j X Y U V P Q R S T : ℝ} (hd : α_i - α_j ≠ 0)
    (e1 : (2 * a - α_i - α_j) * R + (α_j - α_i) * X + (α_j - α_i) * Y = 0)
    (e2 : 2 * R + (2 * a - α_i - α_j) * S + (α_j - α_i) * U + (α_j - α_i) * V = 0)
    (e3 : 2 * S + (2 * a - α_i - α_j) * T + (α_j - α_i) * P + (α_j - α_i) * Q = 0)
    (e4 : (2 * α_j - α_i - a) * X + (a - α_i) * (-Y) + (a - α_i) * R = 0)
    (e5 : -X - Y + (2 * α_j - α_i - a) * U + (a - α_i) * (-V) + (a - α_i) * S + R = 0)
    (e6 : -U - V + (2 * α_j - α_i - a) * P + (a - α_i) * (-Q) + (a - α_i) * T + S = 0) :
    X = -((a - α_i) ^ 2 / (α_i - α_j) ^ 2) * R ∧
    U = -((a - α_i) / (α_i - α_j) ^ 2) * ((a - α_i) * S + 2 * R) ∧
    P = -(1 / (α_i - α_j) ^ 2) * ((a - α_i) ^ 2 * T + 2 * (a - α_i) * S + R) := by
  have hd2 : (α_i - α_j) ^ 2 ≠ 0 := pow_ne_zero 2 hd
  refine ⟨?_, ?_, ?_⟩
  · rw [show -((a - α_i) ^ 2 / (α_i - α_j) ^ 2) * R =
        (-(a - α_i) ^ 2 * R) / (α_i - α_j) ^ 2 by ring, eq_div_iff hd2]
    linear_combination -((α_i - α_j) * e4 - (a - α_i) * e1) / 2
  · rw [show -((a - α_i) / (α_i - α_j) ^ 2) * ((a - α_i) * S + 2 * R) =
        (-(a - α_i) * ((a - α_i) * S + 2 * R)) / (α_i - α_j) ^ 2 by ring, eq_div_iff hd2]
    linear_combination -((α_i - α_j) * e5 - e1 - (a - α_i) * e2) / 2
  · rw [show -(1 / (α_i - α_j) ^ 2) * ((a - α_i) ^ 2 * T + 2 * (a - α_i) * S + R) =
        (-((a - α_i) ^ 2 * T + 2 * (a - α_i) * S + R)) / (α_i - α_j) ^ 2 by ring,
      eq_div_iff hd2]
    linear_combination -((α_i - α_j) * e6 - e2 - (a - α_i) * e3) / 2

private theorem a3_hl_ne_backward {a α_i α_j X Y U V P Q R S T : ℝ} (hd : α_i - α_j ≠ 0)
    (hX : X = -((a - α_i) ^ 2 / (α_i - α_j) ^ 2) * R)
    (hU : U = -((a - α_i) / (α_i - α_j) ^ 2) * ((a - α_i) * S + 2 * R))
    (hP : P = -(1 / (α_i - α_j) ^ 2) * ((a - α_i) ^ 2 * T + 2 * (a - α_i) * S + R))
    (hY : Y = -((a - α_j) ^ 2 / (α_j - α_i) ^ 2) * (-R))
    (hV : V = -((a - α_j) / (α_j - α_i) ^ 2) * ((a - α_j) * (-S) + 2 * (-R)))
    (hQ : Q = -(1 / (α_j - α_i) ^ 2) *
      ((a - α_j) ^ 2 * (-T) + 2 * (a - α_j) * (-S) + (-R))) :
    (2 * a - α_i - α_j) * R + (α_j - α_i) * X + (α_j - α_i) * Y = 0 ∧
    2 * R + (2 * a - α_i - α_j) * S + (α_j - α_i) * U + (α_j - α_i) * V = 0 ∧
    2 * S + (2 * a - α_i - α_j) * T + (α_j - α_i) * P + (α_j - α_i) * Q = 0 ∧
    (2 * α_j - α_i - a) * X + (a - α_i) * (-Y) + (a - α_i) * R = 0 ∧
    -X - Y + (2 * α_j - α_i - a) * U + (a - α_i) * (-V) + (a - α_i) * S + R = 0 ∧
    -U - V + (2 * α_j - α_i - a) * P + (a - α_i) * (-Q) + (a - α_i) * T + S = 0 := by
  have hd' : α_j - α_i ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hd))
  subst hX; subst hU; subst hP; subst hY; subst hV; subst hQ
  exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring,
    by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Explicit solved Lie-bracket characterization of a `g`-self-adjoint Codazzi operator `A` of
type `{n, a3}` (`A e = a • e`, `A f₀ = e + a • f₀`, `A eb = f₀ + a • eb`) on a
finite-dimensional real Lorentzian Lie algebra `(L, g)`. -/
theorem isCodazziOp_a3_iff [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) {A : L →ₗ[ℝ] L} {ι : Type*} {H : ι → Submodule ℝ L}
    {e f₀ eb : L} {α : ι → ℝ} {a : ℝ} (hD : IsA3EigenspaceDecomp g A H e f₀ eb α a) :
    IsCodazziOp g hg.nondegenerate A ↔
      (∀ i j, i ≠ j → ∀ u ∈ H i, ∀ v ∈ H i, ∀ w ∈ H j,
        g ⁅u, v⁆ w = 0 ∧ g ⁅w, u⁆ v + g ⁅w, v⁆ u = 0) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u_i ∈ H i, ∀ u_j ∈ H j, ∀ u_k ∈ H k,
        (α i - α j) ^ 2 * g ⁅u_j, u_k⁆ u_i + (α j - α k) ^ 2 * g ⁅u_j, u_i⁆ u_k = 0) ∧
      (g ⁅e, f₀⁆ e = 0 ∧ g ⁅f₀, e⁆ f₀ = 0 ∧ g ⁅e, eb⁆ e = 0 ∧
        g ⁅eb, f₀⁆ e = -2 * g ⁅e, eb⁆ f₀ ∧
        g ⁅eb, f₀⁆ f₀ = -(1 / 2) * g ⁅e, eb⁆ eb ∧
        g ⁅e, f₀⁆ eb = 5 * g ⁅e, eb⁆ f₀) ∧
      (∀ i, ∀ u_i ∈ H i, ∀ v_i ∈ H i,
        (a - α i = 0 →
          g ⁅e, u_i⁆ e = 0 ∧ g ⁅e, u_i⁆ f₀ = 0 ∧ g ⁅eb, u_i⁆ e = 0 ∧
          g ⁅e, f₀⁆ u_i = 0 ∧ g ⁅f₀, u_i⁆ e = 0 ∧
          -g ⁅e, eb⁆ u_i - g ⁅e, u_i⁆ eb + 2 * g ⁅f₀, u_i⁆ f₀ = 0 ∧
          3 * g ⁅eb, u_i⁆ f₀ - g ⁅f₀, u_i⁆ eb - g ⁅f₀, eb⁆ u_i = 0 ∧
          g ⁅u_i, v_i⁆ e = 0 ∧ g ⁅u_i, v_i⁆ f₀ = 0 ∧
          g ⁅u_i, e⁆ v_i + g ⁅v_i, e⁆ u_i = 0 ∧
          g ⁅u_i, f₀⁆ v_i + g ⁅v_i, f₀⁆ u_i = 0) ∧
        (a - α i ≠ 0 →
          g ⁅u_i, v_i⁆ e = 0 ∧ g ⁅u_i, v_i⁆ f₀ = 0 ∧ g ⁅u_i, v_i⁆ eb = 0 ∧
          g ⁅e, u_i⁆ v_i + g ⁅e, v_i⁆ u_i = 0 ∧
          g ⁅f₀, u_i⁆ v_i + g ⁅f₀, v_i⁆ u_i = 0 ∧
          g ⁅eb, u_i⁆ v_i + g ⁅eb, v_i⁆ u_i = 0 ∧
          g ⁅e, f₀⁆ u_i = 0 ∧ g ⁅e, u_i⁆ e = 0 ∧ g ⁅e, eb⁆ u_i = 0 ∧
          g ⁅e, u_i⁆ f₀ = ((a - α i) ^ 2 / 3) * g ⁅f₀, eb⁆ u_i ∧
          g ⁅f₀, u_i⁆ e = -(((a - α i) ^ 2 / 3) * g ⁅f₀, eb⁆ u_i) ∧
          g ⁅f₀, u_i⁆ f₀ = (2 * (a - α i) / 3) * g ⁅f₀, eb⁆ u_i ∧
          g ⁅e, u_i⁆ eb = (a - α i) *
            ((a - α i) * g ⁅eb, u_i⁆ eb + 2 * g ⁅eb, u_i⁆ f₀ - (2 / 3) * g ⁅f₀, eb⁆ u_i) ∧
          g ⁅eb, u_i⁆ e = -(a - α i) *
            ((a - α i) * g ⁅eb, u_i⁆ eb + 2 * g ⁅eb, u_i⁆ f₀) ∧
          g ⁅f₀, u_i⁆ eb =
            2 * (a - α i) * g ⁅eb, u_i⁆ eb + 3 * g ⁅eb, u_i⁆ f₀ - g ⁅f₀, eb⁆ u_i)) ∧
      (∀ i j, i ≠ j → ∀ u_i ∈ H i, ∀ v_j ∈ H j,
        g ⁅u_i, e⁆ v_j = -((a - α i) ^ 2 / (α i - α j) ^ 2) * g ⁅u_i, v_j⁆ e ∧
        g ⁅u_i, f₀⁆ v_j = -((a - α i) / (α i - α j) ^ 2) *
          ((a - α i) * g ⁅u_i, v_j⁆ f₀ + 2 * g ⁅u_i, v_j⁆ e) ∧
        g ⁅u_i, eb⁆ v_j = -(1 / (α i - α j) ^ 2) *
          ((a - α i) ^ 2 * g ⁅u_i, v_j⁆ eb + 2 * (a - α i) * g ⁅u_i, v_j⁆ f₀ +
            g ⁅u_i, v_j⁆ e)) := by
  have hD' := hD
  rw [isA3EigenspaceDecomp_iff] at hD'
  rcases hD' with ⟨_, hα, _⟩
  rw [isCodazziOp_a3_prelim_iff hg hD]
  have hrad : (g ⁅e, f₀⁆ e = 0 ∧ g ⁅f₀, e⁆ f₀ = 0 ∧ g ⁅e, eb⁆ e = 0 ∧
      3 * g ⁅e, eb⁆ f₀ - g ⁅e, f₀⁆ eb + g ⁅f₀, eb⁆ e = 0 ∧
      2 * g ⁅eb, f₀⁆ f₀ - g ⁅eb, e⁆ eb = 0 ∧
      3 * g ⁅eb, f₀⁆ e - g ⁅eb, e⁆ f₀ + g ⁅e, f₀⁆ eb = 0) ↔
    (g ⁅e, f₀⁆ e = 0 ∧ g ⁅f₀, e⁆ f₀ = 0 ∧ g ⁅e, eb⁆ e = 0 ∧
      g ⁅eb, f₀⁆ e = -2 * g ⁅e, eb⁆ f₀ ∧
      g ⁅eb, f₀⁆ f₀ = -(1 / 2) * g ⁅e, eb⁆ eb ∧
      g ⁅e, f₀⁆ eb = 5 * g ⁅e, eb⁆ f₀) := by
    rw [← lie_skew f₀ eb, ← lie_skew eb e]
    simp only [map_neg, LinearMap.neg_apply]
    exact a3_rad_solve
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr hrad ⟨?_, ?_⟩
  · rintro ⟨hhl, hlh⟩
    refine ⟨fun i u_i hu_i v_i hv_i ↦ ⟨fun ha0 ↦ ?_, fun hane ↦ ?_⟩,
      fun i j hij u_i hu_i v_j hv_j ↦ ?_⟩
    · have hs := hhl i i u_i hu_i v_i hv_i
      have hl := hlh i u_i hu_i
      have hαa : α i = a := by linarith
      have h2aa : 2 * a - a - a = 0 := by ring
      simp only [hαa, sub_self, h2aa] at hs hl
      rw [← lie_skew eb e] at hl
      simp only [map_neg, LinearMap.neg_apply] at hl
      obtain ⟨hE, hX, hU, hF, hP, hBYQ, hVRT⟩ := a3_lh_zero_solve.mp hl
      have huv_e : g ⁅u_i, v_i⁆ e = 0 := by linarith [hs.2.1]
      have huv_f : g ⁅u_i, v_i⁆ f₀ = 0 := by linarith [hs.2.2.1]
      exact ⟨hE, hX, hU, hF, hP, hBYQ, hVRT, huv_e, huv_f,
        by linarith [hs.2.2.2.2.1, huv_e], by linarith [hs.2.2.2.2.2, huv_f]⟩
    · have hs := hhl i i u_i hu_i v_i hv_i
      have hl := hlh i u_i hu_i
      rw [← lie_skew eb e] at hl
      rw [← lie_skew u_i e, ← lie_skew v_i e, ← lie_skew u_i f₀, ← lie_skew v_i f₀,
        ← lie_skew u_i eb, ← lie_skew v_i eb] at hs
      simp only [map_neg, LinearMap.neg_apply] at hs hl
      obtain ⟨hF, hE, hB, hX, hP, hQ, hY, hU, hR⟩ := (a3_lh_ne_solve hane).mp hl
      have huv_e : g ⁅u_i, v_i⁆ e = 0 :=
        (mul_eq_zero.mp (show (a - α i) * g ⁅u_i, v_i⁆ e = 0 by linarith [hs.1])).resolve_left hane
      have huv_f : g ⁅u_i, v_i⁆ f₀ = 0 :=
        (mul_eq_zero.mp (show (a - α i) * g ⁅u_i, v_i⁆ f₀ = 0 by
          linarith [hs.2.1, huv_e])).resolve_left hane
      have huv_eb : g ⁅u_i, v_i⁆ eb = 0 :=
        (mul_eq_zero.mp (show (a - α i) * g ⁅u_i, v_i⁆ eb = 0 by
          linarith [hs.2.2.1, huv_f])).resolve_left hane
      have hskew_e : g ⁅e, u_i⁆ v_i + g ⁅e, v_i⁆ u_i = 0 :=
        (mul_eq_zero.mp (show (a - α i) * (g ⁅e, u_i⁆ v_i + g ⁅e, v_i⁆ u_i) = 0 by
          linarith [hs.2.2.2.1, huv_e])).resolve_left hane
      have hskew_f : g ⁅f₀, u_i⁆ v_i + g ⁅f₀, v_i⁆ u_i = 0 :=
        (mul_eq_zero.mp (show (a - α i) * (g ⁅f₀, u_i⁆ v_i + g ⁅f₀, v_i⁆ u_i) = 0 by
          linarith [hs.2.2.2.2.1, huv_e, huv_f, hskew_e])).resolve_left hane
      have hskew_eb : g ⁅eb, u_i⁆ v_i + g ⁅eb, v_i⁆ u_i = 0 :=
        (mul_eq_zero.mp (show (a - α i) * (g ⁅eb, u_i⁆ v_i + g ⁅eb, v_i⁆ u_i) = 0 by
          linarith [hs.2.2.2.2.2, huv_f, huv_eb, hskew_f])).resolve_left hane
      exact ⟨huv_e, huv_f, huv_eb, hskew_e, hskew_f, hskew_eb,
        hF, hE, hB, hX, hP, hQ, hY, hU, hR⟩
    · have hs := hhl i j u_i hu_i v_j hv_j
      rw [← lie_skew e v_j, ← lie_skew f₀ v_j, ← lie_skew eb v_j] at hs
      simp only [map_neg, LinearMap.neg_apply] at hs
      exact a3_hl_ne_forward (sub_ne_zero.mpr (hα.ne hij))
        hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
  · rintro ⟨h4, h5⟩
    refine ⟨fun i j u_i hu_i v_j hv_j ↦ ?_, fun i u_i hu_i ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij
        by_cases ha0 : a - α i = 0
        · obtain ⟨_, _, _, _, _, _, _, huv_e, huv_f, hskew_e, hskew_f⟩ :=
            (h4 i u_i hu_i v_j hv_j).1 ha0
          have hαa : α i = a := by linarith
          rw [hαa]
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
        · obtain ⟨huv_e, huv_f, huv_eb, hskew_e, hskew_f, hskew_eb, _⟩ :=
            (h4 i u_i hu_i v_j hv_j).2 ha0
          have hs_e : g ⁅e, u_i⁆ v_j = -g ⁅e, v_j⁆ u_i := eq_neg_of_add_eq_zero_left hskew_e
          have hs_f : g ⁅f₀, u_i⁆ v_j = -g ⁅f₀, v_j⁆ u_i := eq_neg_of_add_eq_zero_left hskew_f
          have hs_eb : g ⁅eb, u_i⁆ v_j = -g ⁅eb, v_j⁆ u_i := eq_neg_of_add_eq_zero_left hskew_eb
          rw [← lie_skew u_i e, ← lie_skew v_j e, ← lie_skew u_i f₀, ← lie_skew v_j f₀,
            ← lie_skew u_i eb, ← lie_skew v_j eb]
          simp only [map_neg, LinearMap.neg_apply, huv_e, huv_f, huv_eb, hs_e, hs_f, hs_eb]
          exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
      · obtain ⟨hX, hU, hP⟩ := h5 i j hij u_i hu_i v_j hv_j
        obtain ⟨hY, hV, hQ⟩ := h5 j i (Ne.symm hij) v_j hv_j u_i hu_i
        rw [← lie_skew v_j u_i] at hY hV hQ
        simp only [map_neg, LinearMap.neg_apply] at hY hV hQ
        rw [← lie_skew e v_j, ← lie_skew f₀ v_j, ← lie_skew eb v_j]
        simp only [map_neg, LinearMap.neg_apply]
        exact a3_hl_ne_backward (sub_ne_zero.mpr (hα.ne hij)) hX hU hP hY hV hQ
    · by_cases ha0 : a - α i = 0
      · obtain ⟨hE, hX, hU, hF, hP, hBYQ, hVRT, _⟩ := (h4 i u_i hu_i u_i hu_i).1 ha0
        have hαa : α i = a := by linarith
        simp only [hαa, sub_self]
        rw [← lie_skew eb e, map_neg, LinearMap.neg_apply]
        exact a3_lh_zero_solve.mpr ⟨hE, hX, hU, hF, hP, hBYQ, hVRT⟩
      · obtain ⟨_, _, _, _, _, _, hF, hE, hB, hX, hP, hQ, hY, hU, hR⟩ :=
          (h4 i u_i hu_i u_i hu_i).2 ha0
        rw [← lie_skew eb e, map_neg, LinearMap.neg_apply]
        exact (a3_lh_ne_solve ha0).mpr ⟨hF, hE, hB, hX, hP, hQ, hY, hU, hR⟩

/-- Single-eigenspace specialization of `isCodazziOp_a3_iff` when `α ≠ a`. -/
theorem isCodazziOp_a3_single_iff [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) {A : L →ₗ[ℝ] L} {H : Submodule ℝ L}
    {e f₀ eb : L} {α a : ℝ} (hαa : α ≠ a)
    (hD : IsA3EigenspaceDecomp g A (fun _ : Unit ↦ H) e f₀ eb (fun _ : Unit ↦ α) a) :
    IsCodazziOp g hg.nondegenerate A ↔
      (g ⁅e, f₀⁆ e = 0 ∧ g ⁅f₀, e⁆ f₀ = 0 ∧ g ⁅e, eb⁆ e = 0 ∧
        g ⁅eb, f₀⁆ e = -2 * g ⁅e, eb⁆ f₀ ∧
        g ⁅eb, f₀⁆ f₀ = -(1 / 2) * g ⁅e, eb⁆ eb ∧
        g ⁅e, f₀⁆ eb = 5 * g ⁅e, eb⁆ f₀) ∧
      (∀ u ∈ H, ∀ v ∈ H, ⁅u, v⁆ ∈ H) ∧
      (∀ u ∈ H, ∀ v ∈ H,
        g ⁅e, u⁆ v + g ⁅e, v⁆ u = 0 ∧
        g ⁅f₀, u⁆ v + g ⁅f₀, v⁆ u = 0 ∧
        g ⁅eb, u⁆ v + g ⁅eb, v⁆ u = 0) ∧
      (∀ u ∈ H,
        g ⁅e, f₀⁆ u = 0 ∧ g ⁅e, u⁆ e = 0 ∧ g ⁅e, eb⁆ u = 0 ∧
        g ⁅e, u⁆ f₀ = ((a - α) ^ 2 / 3) * g ⁅f₀, eb⁆ u ∧
        g ⁅f₀, u⁆ e = -(((a - α) ^ 2 / 3) * g ⁅f₀, eb⁆ u) ∧
        g ⁅f₀, u⁆ f₀ = (2 * (a - α) / 3) * g ⁅f₀, eb⁆ u ∧
        g ⁅e, u⁆ eb = (a - α) *
          ((a - α) * g ⁅eb, u⁆ eb + 2 * g ⁅eb, u⁆ f₀ - (2 / 3) * g ⁅f₀, eb⁆ u) ∧
        g ⁅eb, u⁆ e = -(a - α) *
          ((a - α) * g ⁅eb, u⁆ eb + 2 * g ⁅eb, u⁆ f₀) ∧
        g ⁅f₀, u⁆ eb =
          2 * (a - α) * g ⁅eb, u⁆ eb + 3 * g ⁅eb, u⁆ f₀ - g ⁅f₀, eb⁆ u) := by
  have hane : a - α ≠ 0 := sub_ne_zero.mpr hαa.symm
  have hmem (x : L) : x ∈ H ↔ g x e = 0 ∧ g x f₀ = 0 ∧ g x eb = 0 := by
    simpa only [ciSup_const] using hD.mem_iSup_iff hg.symm x
  rw [isCodazziOp_a3_iff hg hD]
  refine ⟨fun ⟨_, _, hrad, h4, _⟩ ↦ ⟨hrad, fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_,
      fun u hu ↦ ?_⟩,
    fun ⟨hrad, hsub, hskew, hnull⟩ ↦ ⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
      fun i j _ hij ↦ (hij (Subsingleton.elim i j)).elim, hrad,
      fun _ u hu v hv ↦ ⟨fun ha0 ↦ (hane ha0).elim, fun _ ↦ ?_⟩,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩⟩
  · obtain ⟨h1, h2, h3, _⟩ := (h4 () u hu v hv).2 hane
    exact (hmem ⁅u, v⁆).mpr ⟨h1, h2, h3⟩
  · obtain ⟨_, _, _, s1, s2, s3, _⟩ := (h4 () u hu v hv).2 hane
    exact ⟨s1, s2, s3⟩
  · obtain ⟨_, _, _, _, _, _, r⟩ := (h4 () u hu u hu).2 hane
    exact r
  · obtain ⟨h1, h2, h3⟩ := (hmem ⁅u, v⁆).mp (hsub u hu v hv)
    obtain ⟨s1, s2, s3⟩ := hskew u hu v hv
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hnull u hu
    exact ⟨h1, h2, h3, s1, s2, s3, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩

end MainA3

/-! ### 4. Five-Dimensional Counterexample to the `\bar{e}` vs. `e` Misprint in Type `{n, a3}` -/

section MainA3Item5Counterexample

private def m4Emb : (Fin 4 → ℝ) →ₗ[ℝ] LieAlgebra.SpecialLinear.sl (Fin 4) ℝ where
  toFun v :=
    ⟨Matrix.of ![![0, v 0, 0, v 2], ![0, 0, v 0, v 1], ![0, 0, 0, v 3], ![0, 0, 0, 0]],
      LinearMap.mem_ker.mpr (by simp [Matrix.trace, Fin.sum_univ_four])⟩
  map_add' u v := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c v := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem m4Emb_lie (u v : Fin 4 → ℝ) :
    ⁅m4Emb u, m4Emb v⁆ =
      m4Emb ![0, u 0 * v 3 - v 0 * u 3, u 0 * v 1 - v 0 * u 1, 0] := by
  apply Subtype.ext
  change (m4Emb u).1 * (m4Emb v).1 - (m4Emb v).1 * (m4Emb u).1 = _
  ext i j; (fin_cases i <;> fin_cases j <;> simp [m4Emb]); ring

private def M4NilpLie : LieSubalgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 4) ℝ) :=
  { LinearMap.range m4Emb with
    lie_mem' := by
      rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨_, (m4Emb_lie u v).symm⟩ }

private abbrev MainA3TypoLie := M4NilpLie × LieAlgebra.Orthogonal.so (Fin 2) ℝ

private def mainA3So2Gen : LieAlgebra.Orthogonal.so (Fin 2) ℝ :=
  ⟨Matrix.of ![![0, 1], ![-1, 0]], by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private theorem mainA3So2_eq_smul (S : LieAlgebra.Orthogonal.so (Fin 2) ℝ) :
    S = (S.1 0 1) • mainA3So2Gen := by
  have hS := (LieAlgebra.Orthogonal.mem_so (Fin 2) ℝ S.1).mp S.2
  have h00 : S.1 0 0 = 0 := by
    have h := congr_fun (congr_fun hS 0) 0; simp at h; linarith
  have h11 : S.1 1 1 = 0 := by
    have h := congr_fun (congr_fun hS 1) 1; simp at h; linarith
  have h10 : S.1 1 0 = -S.1 0 1 := by
    have h := congr_fun (congr_fun hS 0) 1; simp at h; linarith
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [mainA3So2Gen, h00, h11, h10]

private def m5Emb : (Fin 5 → ℝ) →ₗ[ℝ] MainA3TypoLie where
  toFun c := (⟨m4Emb ![c 0, -c 1, -c 2, c 4], ⟨![c 0, -c 1, -c 2, c 4], rfl⟩⟩,
    c 3 • mainA3So2Gen)
  map_add' x y := by
    dsimp only [Pi.add_apply]
    refine Prod.ext (Subtype.ext ?_) (by simp [add_smul])
    change m4Emb ![x 0 + y 0, -(x 1 + y 1), -(x 2 + y 2), x 4 + y 4] =
      m4Emb ![x 0, -x 1, -x 2, x 4] + m4Emb ![y 0, -y 1, -y 2, y 4]
    rw [← map_add]
    congr 1
    ext k; (fin_cases k <;> simp); all_goals ring
  map_smul' r x := by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    refine Prod.ext (Subtype.ext ?_) (by simp [mul_smul])
    change m4Emb ![r * x 0, -(r * x 1), -(r * x 2), r * x 4] =
      r • m4Emb ![x 0, -x 1, -x 2, x 4]
    rw [← map_smul]
    congr 1
    ext k; fin_cases k <;> simp

private def m5Coords : MainA3TypoLie →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun p := ![p.1.1.1 0 1, -p.1.1.1 1 3, -p.1.1.1 0 3, p.2.1 0 1, p.1.1.1 2 3]
  map_add' p q := by ext k; (fin_cases k <;> simp); all_goals ring
  map_smul' r p := by ext k; fin_cases k <;> simp

private theorem m5Emb_m5Coords (p : MainA3TypoLie) : m5Emb (m5Coords p) = p := by
  obtain ⟨⟨_, ⟨v, hv⟩⟩, S⟩ := p
  refine Prod.ext (Subtype.ext ?_) ?_
  · dsimp [m5Emb, m5Coords]
    rw [← hv]
    congr 1
    ext k; fin_cases k <;> simp [m4Emb]
  · dsimp [m5Emb, m5Coords]
    exact (mainA3So2_eq_smul S).symm

private theorem m5Coords_m5Emb (c : Fin 5 → ℝ) : m5Coords (m5Emb c) = c := by
  ext k; fin_cases k <;> simp [m5Coords, m5Emb, m4Emb, mainA3So2Gen]

private def m5LinearEquiv : (Fin 5 → ℝ) ≃ₗ[ℝ] MainA3TypoLie :=
  { m5Emb with
    invFun := m5Coords
    left_inv := m5Coords_m5Emb
    right_inv := m5Emb_m5Coords }

private theorem m5Emb_lie (x y : Fin 5 → ℝ) :
    ⁅m5Emb x, m5Emb y⁆ =
      m5Emb ![0, -(x 0 * y 4 - y 0 * x 4), x 0 * y 1 - y 0 * x 1, 0, 0] := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · change ⁅m4Emb ![x 0, -x 1, -x 2, x 4], m4Emb ![y 0, -y 1, -y 2, y 4]⁆ = _
    rw [m4Emb_lie]
    congr 1
    ext k; (fin_cases k <;> simp); ring
  · change ⁅x 3 • mainA3So2Gen, y 3 • mainA3So2Gen⁆ = (0 : ℝ) • mainA3So2Gen
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero, zero_smul]

private def m5Bilin : LinearMap.BilinForm ℝ MainA3TypoLie :=
  LinearMap.mk₂ ℝ
    (fun p q ↦
      let x := m5Coords p
      let y := m5Coords q
      x 0 * y 0 + x 1 * y 1 + x 3 * y 3 + x 2 * y 4 + x 4 * y 2)
    (fun _ _ _ ↦ by simp only [map_add, Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add, Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring)

private def m5CoordOp : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun c := ![-c 0, 0, c 3, c 4, 0]
  map_add' x y := by ext k; (fin_cases k <;> simp); ring
  map_smul' r x := by ext k; fin_cases k <;> simp

private def m5Op : MainA3TypoLie →ₗ[ℝ] MainA3TypoLie :=
  m5Emb.comp (m5CoordOp.comp m5Coords)

private theorem m5Coords_m5Op (p : MainA3TypoLie) :
    m5Coords (m5Op p) = ![-m5Coords p 0, 0, m5Coords p 3, m5Coords p 4, 0] := by
  simp [m5Op, m5CoordOp, m5Coords_m5Emb]

private def m5Unit (i : Fin 5) : Fin 5 → ℝ := Pi.single i 1

private def m5Basis (i : Fin 5) : MainA3TypoLie := m5Emb (m5Unit i)

private theorem m5Bilin_lie_basis (i j k : Fin 5) :
    m5Bilin ⁅m5Basis i, m5Basis j⁆ (m5Basis k) =
      -(m5Unit i 0 * m5Unit j 4 - m5Unit j 0 * m5Unit i 4) * m5Unit k 1 +
      (m5Unit i 0 * m5Unit j 1 - m5Unit j 0 * m5Unit i 1) * m5Unit k 4 := by
  have h := m5Emb_lie (m5Unit i) (m5Unit j)
  dsimp only [m5Basis]
  rw [h]
  simp [m5Bilin, m5Coords_m5Emb]

private theorem m5_isLorentzian : IsLorentzianBilin m5Bilin := by
  have hgSymm : m5Bilin.IsSymm :=
    ⟨fun p q ↦ by simp only [m5Bilin, LinearMap.mk₂_apply]; ring⟩
  let proj24 : MainA3TypoLie →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun p ↦ (m5Coords p 2, m5Coords p 4)
      map_add' := fun p q ↦ by simp
      map_smul' := fun r p ↦ by simp }
  refine isLorentzianBilin_of_hyperbolic_split m5Bilin hgSymm (m5Basis 2) (m5Basis 4)
    (LinearMap.ker proj24)
    (by simp [m5Bilin, m5Basis, m5Unit, m5Coords_m5Emb])
    (by simp [m5Bilin, m5Basis, m5Unit, m5Coords_m5Emb])
    (by simp [m5Bilin, m5Basis, m5Unit, m5Coords_m5Emb])
    (fun u hu ↦ by
      obtain ⟨_, h4⟩ : m5Coords u 2 = 0 ∧ m5Coords u 4 = 0 := Prod.mk.inj hu
      simp [m5Bilin, m5Basis, m5Unit, m5Coords_m5Emb, h4])
    (fun u hu ↦ by
      obtain ⟨h2, _⟩ : m5Coords u 2 = 0 ∧ m5Coords u 4 = 0 := Prod.mk.inj hu
      simp [m5Bilin, m5Basis, m5Unit, m5Coords_m5Emb, h2])
    (fun u hu hne ↦ ?_)
    (fun v ↦ ⟨m5Coords v 2, m5Coords v 4,
      m5Emb ![m5Coords v 0, m5Coords v 1, 0, m5Coords v 3, 0],
      by change (m5Coords _ 2, m5Coords _ 4) = (0, 0); simp [m5Coords_m5Emb], ?_⟩)
  · obtain ⟨h2, h4⟩ : m5Coords u 2 = 0 ∧ m5Coords u 4 = 0 := Prod.mk.inj hu
    have hentry : m5Coords u 0 ≠ 0 ∨ m5Coords u 1 ≠ 0 ∨ m5Coords u 3 ≠ 0 := by
      by_contra! hc
      apply hne
      rw [← m5Emb_m5Coords u]
      have h0 : m5Coords u = 0 := by
        ext k; fin_cases k <;> simp [hc.1, hc.2.1, h2, hc.2.2, h4]
      rw [h0, map_zero]
    change 0 < m5Coords u 0 * m5Coords u 0 + m5Coords u 1 * m5Coords u 1 +
      m5Coords u 3 * m5Coords u 3 + m5Coords u 2 * m5Coords u 4 +
      m5Coords u 4 * m5Coords u 2
    rw [h2, h4]
    rcases hentry with h | h | h <;>
      nlinarith [mul_self_pos.mpr h, mul_self_nonneg (m5Coords u 0),
        mul_self_nonneg (m5Coords u 1), mul_self_nonneg (m5Coords u 3)]
  · apply m5LinearEquiv.symm.injective
    change m5Coords v = m5Coords _
    simp only [map_add, map_smul, m5Basis, m5Unit, m5Coords_m5Emb]
    ext k; fin_cases k <;> simp

private def m5H (i : Fin 2) : Submodule ℝ MainA3TypoLie :=
  Submodule.span ℝ {m5Basis (i.castAdd 3)}

private def m5Alpha : Fin 2 → ℝ := ![-1, 0]

private theorem m5_finrank : Module.finrank ℝ MainA3TypoLie = 5 :=
  m5LinearEquiv.finrank_eq.symm.trans (Module.finrank_fin_fun ℝ)

private theorem m5_isDecomp :
    IsA3EigenspaceDecomp m5Bilin m5Op m5H (m5Basis 2) (m5Basis 3) (m5Basis 4) m5Alpha 0 := by
  have hSA : IsGSelfAdjoint m5Bilin m5Op := fun p q ↦ by
    simp [m5Bilin, m5Coords_m5Op]
    ring
  have hα : Function.Injective m5Alpha := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [m5Alpha] at hij ⊢
  have htop : (⨆ i, m5H i) ⊔ Submodule.span ℝ {m5Basis 2, m5Basis 3, m5Basis 4} = ⊤ := by
    rw [eq_top_iff]
    intro p _
    have hp : p = (m5Coords p 0 • m5Basis 0 + m5Coords p 1 • m5Basis 1) +
        (m5Coords p 2 • m5Basis 2 + m5Coords p 3 • m5Basis 3 + m5Coords p 4 • m5Basis 4) := by
      apply m5LinearEquiv.symm.injective
      change m5Coords p = m5Coords _
      simp only [map_add, map_smul, m5Basis, m5Unit, m5Coords_m5Emb]
      ext k; fin_cases k <;> simp
    rw [hp]
    refine Submodule.add_mem_sup ?_ ?_
    · exact add_mem (le_iSup m5H 0 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        (le_iSup m5H 1 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    · exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  rw [isA3EigenspaceDecomp_iff]
  refine ⟨hSA, hα, htop, fun i u hu ↦ ?_,
    by simp [m5Bilin, m5Basis, m5Unit, m5Coords_m5Emb],
    by simp [m5Bilin, m5Basis, m5Unit, m5Coords_m5Emb],
    by simp [m5Bilin, m5Basis, m5Unit, m5Coords_m5Emb],
    by simp [m5Bilin, m5Basis, m5Unit, m5Coords_m5Emb],
    by simp [m5Bilin, m5Basis, m5Unit, m5Coords_m5Emb],
    by simp [m5Bilin, m5Basis, m5Unit, m5Coords_m5Emb],
    fun i u hu ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    fin_cases i <;> simp [m5Bilin, m5Basis, m5Unit, m5Coords_m5Emb]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    apply m5LinearEquiv.symm.injective
    change m5Coords _ = m5Coords _
    fin_cases i <;>
      (ext k; fin_cases k <;> simp [map_smul, m5Coords_m5Op, m5Alpha, m5Basis, m5Unit,
        m5Coords_m5Emb])
  · apply m5LinearEquiv.symm.injective
    change m5Coords _ = m5Coords _
    ext k; fin_cases k <;> simp [m5Coords_m5Op, m5Basis, m5Unit, m5Coords_m5Emb]
  · apply m5LinearEquiv.symm.injective
    change m5Coords _ = m5Coords _
    ext k; fin_cases k <;> simp [m5Coords_m5Op, m5Basis, m5Unit, m5Coords_m5Emb]
  · apply m5LinearEquiv.symm.injective
    change m5Coords _ = m5Coords _
    ext k; fin_cases k <;> simp [m5Coords_m5Op, m5Basis, m5Unit, m5Coords_m5Emb]

private theorem m5_isCodazzi : IsCodazziOp m5Bilin m5_isLorentzian.nondegenerate m5Op := by
  let _ : FiniteDimensional ℝ MainA3TypoLie :=
    Module.finite_of_finrank_pos (by rw [m5_finrank]; decide)
  rw [isCodazziOp_a3_iff m5_isLorentzian m5_isDecomp]
  refine ⟨fun i j hij u hu v hv w hw ↦ ?_,
    fun i j k hij hjk hik ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> contradiction,
    by simp only [m5Bilin_lie_basis]; simp [m5Unit],
    fun i u_i hu_i v_i hv_i ↦ ?_,
    fun i j hij u_i hu_i v_j hv_j ↦ ?_⟩
  · obtain ⟨cu, hcu⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨cv, hcv⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨cw, hcw⟩ := Submodule.mem_span_singleton.mp hw
    rw [← hcu, ← hcv, ← hcw]
    simp only [smul_lie, lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, m5Bilin_lie_basis]
    fin_cases i <;> fin_cases j <;> simp [m5Unit] at hij ⊢
  · obtain ⟨cu, hcu⟩ := Submodule.mem_span_singleton.mp hu_i
    obtain ⟨cv, hcv⟩ := Submodule.mem_span_singleton.mp hv_i
    rw [← hcu, ← hcv]
    simp only [smul_lie, lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, m5Bilin_lie_basis]
    fin_cases i
    · refine ⟨fun h ↦ by simp [m5Alpha] at h, fun _ ↦ ?_⟩
      simp [m5Unit, m5Alpha]
    · refine ⟨fun _ ↦ ?_, fun h ↦ (h (by simp [m5Alpha])).elim⟩
      simp [m5Unit]
  · obtain ⟨cu, hcu⟩ := Submodule.mem_span_singleton.mp hu_i
    obtain ⟨cv, hcv⟩ := Submodule.mem_span_singleton.mp hv_j
    rw [← hcu, ← hcv]
    simp only [smul_lie, lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, m5Bilin_lie_basis]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [m5Unit, m5Alpha]
    · simp [m5Unit, m5Alpha]
    · exact (hij rfl).elim

/-- Concrete 5-dimensional nilpotent Lorentzian Lie algebra admitting a `{n, a3}` eigenspace
decomposition (`α = ![-1, 0]`, `a = 0`) on which `A` is genuinely a `g`-self-adjoint Codazzi
operator (`IsCodazziOp g hg.nondegenerate A`), while the literal `[u_i, v_j], eb` formula in the
mixed `[u_i, f₀]` relation fails (`0 ≠ -2`). -/
theorem counterexample_thm_maina3_item5_typo :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℝ L) (_ : FiniteDimensional ℝ L)
      (g : LinearMap.BilinForm ℝ L) (hg : IsLorentzianBilin g)
      (A : L →ₗ[ℝ] L) (H : Fin 2 → Submodule ℝ L) (e f₀ eb : L) (α : Fin 2 → ℝ) (a : ℝ),
      Module.finrank ℝ L = 5 ∧
      IsA3EigenspaceDecomp g A H e f₀ eb α a ∧
      IsCodazziOp g hg.nondegenerate A ∧
      ¬ (∀ i j, i ≠ j → ∀ u_i ∈ H i, ∀ v_j ∈ H j,
          g ⁅u_i, f₀⁆ v_j = -((a - α i) / (α i - α j) ^ 2) *
            ((a - α i) * g ⁅u_i, v_j⁆ f₀ + 2 * g ⁅u_i, v_j⁆ eb)) := by
  let _ : FiniteDimensional ℝ MainA3TypoLie :=
    Module.finite_of_finrank_pos (by rw [m5_finrank]; decide)
  have hNotTypo : ¬ (∀ i j, i ≠ j → ∀ u_i ∈ m5H i, ∀ v_j ∈ m5H j,
      m5Bilin ⁅u_i, m5Basis 3⁆ v_j = -((0 - m5Alpha i) / (m5Alpha i - m5Alpha j) ^ 2) *
        ((0 - m5Alpha i) * m5Bilin ⁅u_i, v_j⁆ (m5Basis 3) +
          2 * m5Bilin ⁅u_i, v_j⁆ (m5Basis 4))) := by
    intro hbad
    have h01 := hbad 0 1 (by decide) (m5Basis 0) (Submodule.subset_span rfl)
      (m5Basis 1) (Submodule.subset_span rfl)
    simp only [m5Bilin_lie_basis] at h01
    simp [m5Unit, m5Alpha] at h01
  exact ⟨MainA3TypoLie, inferInstance, inferInstance, inferInstance,
    m5Bilin, m5_isLorentzian, m5Op, m5H, m5Basis 2, m5Basis 3, m5Basis 4, m5Alpha, 0,
    m5_finrank, m5_isDecomp, m5_isCodazzi, hNotTypo⟩

end MainA3Item5Counterexample

end Papers.arxiv_2402_16381
