module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Firouzi Parizi, A. Alijani, M. A.
   Dehghan, "Biframes and some of their properties", arXiv:2405.16990,
   https://arxiv.org/abs/2405.16990, DOI: https://doi.org/10.1186/s13660-022-02844-7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16990.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Fourier.AddCircle

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Working Examples of Biframes, Pair Frames, and b-Riesz Bases

Formalization of all working examples and concrete constructions from Sections 3, 4, 5, and 6 of
`main.tex` (`arXiv:2405.16990`), proved under standard Lean axioms.

## Main declarations

- Section 3 (`main.tex:157-250`, Examples 3.3(i)–(v) and 3.4):
  `example35IF`, `example35IG`, `example_35_i_not_isBesselFamily_f`,
  `example_35_i_not_isBesselFamily_g`, `example_35_i_isBiframeWithBounds`,
  `example35IIF`, `example35IIG`, `example_35_ii_isBesselFamily_f`,
  `example_35_ii_isBesselFamily_g`, `example_35_ii_not_isBiframe`,
  `example35IIIF`, `example35IIIG`, `example_35_iii_isHilbertFrame_f`,
  `example_35_iii_isHilbertFrame_g`, `example_35_iii_not_isBiframe`,
  `example35IVF`, `example35IVG`, `example_35_iv_isRieszBasis_f`,
  `example_35_iv_isRieszBasis_g`, `example_35_iv_not_isBiframe`,
  `example_35_v_not_isBiframe`, `example37F`, `example37GCorrected`,
  `example_37_isPairFrame`, `example_37_not_isBiframe`.
- Section 4 (`main.tex:355-393`, Example 4.5):
  `example42Op`, `example_42_op_inner_self_nonneg`, `example_42_op_inner_self_pos`,
  `example_42_op_not_isSelfAdjoint`, `example_42_op_not_isPositive`.
- Section 4 (`main.tex:418-441`, Example 4.7(i)–(ii)):
  `example41IF`, `example41IG`, `example_41_i_isHilbertFrame_f`,
  `example_41_i_not_isBesselFamily_g`, `example_41_i_isBiframeWithBounds`,
  `example41IGParseval`, `example_41_i_isParsevalBiframe`,
  `example41IIF`, `example41IIG`, `example_41_ii_isBesselFamily_f`,
  `example_41_ii_not_isBesselFamily_g`, `example_41_ii_isParsevalBiframe`.
- Section 6 (`main.tex:680-811`, Examples 6.6(ii), 6.9, 6.10 (`(Q_4)`), 6.12, and 6.13):
  `example71IIE`, `example71IIF`, `example_71_ii_isBiframeWithBounds`,
  `example_71_ii_not_orthonormal_f`, `example54E`, `example54Delta`, `example54F`,
  `example_54_isPairFrame_e`, `example_54_isPairFrame_delta`,
  `exampleQ4E`, `exampleQ4F`, `exampleQ4G`,
  `example_q4_isBiframeWithBounds_ef`, `example_q4_isBiframeWithBounds_eg`,
  `example_q4_not_isBiframe_fg`, `example58F`, `example58G`,
  `example_58_isParsevalBiframe`, `example_58_not_isBiframe_ef`,
  `example_58_not_isBiframe_eg`, `example72E`, `example72F`, `example72G`,
  `example_72_isBiframe_ef`, `example_72_not_isBiframe_eg`,
  `example_72_isBiframeWithBounds_fg`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2405_16990/Counterexamples.lean` for
discrepancies in the printed text of Examples 3.4, 4.7(i), and 6.13 together with the
corrected formulas formalized here.
-/

public section

open Filter Set Topology InnerProductSpace
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace Papers.arxiv_2405_16990

section Helpers

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma hb_inner_self (e : HilbertBasis ι 𝕜 H) (i : ι) : ⟪e i, e i⟫_𝕜 = 1 := by
  rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; simp

private lemma hb_inner_ne (e : HilbertBasis ι 𝕜 H) {i j : ι} (hij : i ≠ j) :
    ⟪e i, e j⟫_𝕜 = 0 := e.orthonormal.2 hij

private lemma hb_norm_sq (e : HilbertBasis ι 𝕜 H) (i : ι) : ‖e i‖ ^ 2 = 1 := by
  rw [e.orthonormal.1 i, one_pow]

private lemma hb_hasSum_norm_sq (e : HilbertBasis ι 𝕜 H) (x : H) :
    HasSum (fun i ↦ ‖⟪e i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (RCLike.reCLM (K := 𝕜)).hasSum (e.hasSum_inner_mul_inner x x)
  have hterm : (fun i ↦ RCLike.re (⟪x, e i⟫_𝕜 * ⟪e i, x⟫_𝕜)) = fun i ↦ ‖⟪e i, x⟫_𝕜‖ ^ 2 := by
    funext i
    rw [← inner_conj_symm (e i) x, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re,
      RCLike.norm_conj]
  simpa only [RCLike.reCLM_apply, hterm, inner_self_eq_norm_sq (𝕜 := 𝕜)] using h

private lemma hb_summable_norm_sq (e : HilbertBasis ι 𝕜 H) (x : H) :
    Summable (fun i ↦ ‖⟪e i, x⟫_𝕜‖ ^ 2) := (hb_hasSum_norm_sq e x).summable

private lemma hb_tsum_norm_sq (e : HilbertBasis ι 𝕜 H) (x : H) :
    (∑' i, ‖⟪e i, x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2 := (hb_hasSum_norm_sq e x).tsum_eq

private lemma inner_ofReal_smul_left (c : ℝ) (u x : H) :
    ⟪RCLike.ofReal (K := 𝕜) c • u, x⟫_𝕜 = RCLike.ofReal (K := 𝕜) c * ⟪u, x⟫_𝕜 := by
  rw [inner_smul_left, RCLike.conj_ofReal]

private lemma inner_ofReal_smul_right (c : ℝ) (u x : H) :
    ⟪x, RCLike.ofReal (K := 𝕜) c • u⟫_𝕜 = RCLike.ofReal (K := 𝕜) c * ⟪x, u⟫_𝕜 :=
  inner_smul_right _ _ _

private lemma norm_ofReal_smul_inner_sq (c : ℝ) (u x : H) :
    ‖⟪RCLike.ofReal (K := 𝕜) c • u, x⟫_𝕜‖ ^ 2 = c ^ 2 * ‖⟪u, x⟫_𝕜‖ ^ 2 := by
  rw [inner_ofReal_smul_left, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]

private lemma inner_ofReal_smul_prod (a b : ℝ) (u x : H) :
    ⟪RCLike.ofReal (K := 𝕜) a • u, x⟫_𝕜 * ⟪x, RCLike.ofReal (K := 𝕜) b • u⟫_𝕜 =
      RCLike.ofReal (K := 𝕜) ((a * b) * ‖⟪u, x⟫_𝕜‖ ^ 2) := by
  rw [inner_ofReal_smul_left, inner_ofReal_smul_right]
  have hconj : ⟪u, x⟫_𝕜 * ⟪x, u⟫_𝕜 = RCLike.ofReal (K := 𝕜) (‖⟪u, x⟫_𝕜‖ ^ 2) := by
    rw [← inner_conj_symm u x, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.norm_conj]
  calc (RCLike.ofReal (K := 𝕜) a * ⟪u, x⟫_𝕜) * (RCLike.ofReal (K := 𝕜) b * ⟪x, u⟫_𝕜)
      = (RCLike.ofReal (K := 𝕜) a * RCLike.ofReal (K := 𝕜) b) * (⟪u, x⟫_𝕜 * ⟪x, u⟫_𝕜) := by
          ring
    _ = RCLike.ofReal (K := 𝕜) ((a * b) * ‖⟪u, x⟫_𝕜‖ ^ 2) := by
          rw [← RCLike.ofReal_mul, hconj, ← RCLike.ofReal_mul]

private lemma ofReal_eq_zero_iff (s : ℝ) : RCLike.ofReal (K := 𝕜) s = 0 ↔ s = 0 :=
  ⟨fun h ↦ RCLike.ofReal_injective (h.trans (RCLike.ofReal_zero (K := 𝕜)).symm),
    fun h ↦ h ▸ RCLike.ofReal_zero⟩

private lemma diag_biframe_of_bounds (e : HilbertBasis ℕ 𝕜 H) {f g : ℕ → H} {c : ℕ → ℝ} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hc : ∀ k, A ≤ c k ∧ c k ≤ B)
    (hterm : ∀ x k, ⟪f k, x⟫_𝕜 * ⟪x, g k⟫_𝕜 = RCLike.ofReal (K := 𝕜) (c k * ‖⟪e k, x⟫_𝕜‖ ^ 2)) :
    IsBiframeWithBounds 𝕜 f g A B := by
  rw [isBiframeWithBounds_iff]; refine ⟨hA, hB, fun x ↦ ?_⟩
  have hbase := hb_summable_norm_sq e x
  have hsumB : Summable (fun k ↦ B * ‖⟪e k, x⟫_𝕜‖ ^ 2) := hbase.mul_left B
  have hsumA : Summable (fun k ↦ A * ‖⟪e k, x⟫_𝕜‖ ^ 2) := hbase.mul_left A
  have hsum : Summable (fun k ↦ c k * ‖⟪e k, x⟫_𝕜‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hA.le.trans (hc k).1) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (hc k).2 (sq_nonneg _)) hsumB
  refine ⟨∑' k, c k * ‖⟪e k, x⟫_𝕜‖ ^ 2, ?_, ?_, ?_⟩
  · simp_rw [hterm x]; exact (RCLike.ofRealCLM (K := 𝕜)).hasSum hsum.hasSum
  · calc A * ‖x‖ ^ 2 = ∑' k, A * ‖⟪e k, x⟫_𝕜‖ ^ 2 := by rw [tsum_mul_left, hb_tsum_norm_sq]
      _ ≤ ∑' k, c k * ‖⟪e k, x⟫_𝕜‖ ^ 2 :=
          hsumA.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right (hc k).1 (sq_nonneg _)) hsum
  · calc ∑' k, c k * ‖⟪e k, x⟫_𝕜‖ ^ 2 ≤ ∑' k, B * ‖⟪e k, x⟫_𝕜‖ ^ 2 :=
          hsum.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right (hc k).2 (sq_nonneg _)) hsumB
      _ = B * ‖x‖ ^ 2 := by rw [tsum_mul_left, hb_tsum_norm_sq]

private lemma even_odd_biframe_of_bounds (e : HilbertBasis ℕ 𝕜 H) {f g : ℕ → H} {a b : ℕ → ℝ}
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : ∀ m, 0 ≤ a m ∧ a m ≤ B) (hb : ∀ m, 0 ≤ b m ∧ b m ≤ B)
    (hab : ∀ m, A ≤ a m + b m ∧ a m + b m ≤ B)
    (heven : ∀ x m, ⟪f (2 * m), x⟫_𝕜 * ⟪x, g (2 * m)⟫_𝕜 =
      RCLike.ofReal (K := 𝕜) (a m * ‖⟪e m, x⟫_𝕜‖ ^ 2))
    (hodd : ∀ x m, ⟪f (2 * m + 1), x⟫_𝕜 * ⟪x, g (2 * m + 1)⟫_𝕜 =
      RCLike.ofReal (K := 𝕜) (b m * ‖⟪e m, x⟫_𝕜‖ ^ 2)) :
    IsBiframeWithBounds 𝕜 f g A B := by
  rw [isBiframeWithBounds_iff]; refine ⟨hA, hB, fun x ↦ ?_⟩
  have hbase := hb_summable_norm_sq e x
  have hsumB := hbase.mul_left B
  have hsumA := hbase.mul_left A
  have hsum_a := Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (ha m).1 (sq_nonneg _))
    (fun m ↦ mul_le_mul_of_nonneg_right (ha m).2 (sq_nonneg _)) hsumB
  have hsum_b := Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hb m).1 (sq_nonneg _))
    (fun m ↦ mul_le_mul_of_nonneg_right (hb m).2 (sq_nonneg _)) hsumB
  let ψ : ℕ → 𝕜 := fun k ↦ ⟪f k, x⟫_𝕜 * ⟪x, g k⟫_𝕜
  have he : HasSum (fun m ↦ ψ (2 * m)) (RCLike.ofReal (K := 𝕜) (∑' m, a m * ‖⟪e m, x⟫_𝕜‖ ^ 2)) := by
    have hfun : (fun m ↦ ψ (2 * m)) = fun m ↦ RCLike.ofReal (K := 𝕜) (a m * ‖⟪e m, x⟫_𝕜‖ ^ 2) :=
      funext (heven x)
    exact hfun ▸ (RCLike.ofRealCLM (K := 𝕜)).hasSum hsum_a.hasSum
  have ho : HasSum (fun m ↦ ψ (2 * m + 1))
      (RCLike.ofReal (K := 𝕜) (∑' m, b m * ‖⟪e m, x⟫_𝕜‖ ^ 2)) := by
    have hfun : (fun m ↦ ψ (2 * m + 1)) =
        fun m ↦ RCLike.ofReal (K := 𝕜) (b m * ‖⟪e m, x⟫_𝕜‖ ^ 2) := funext (hodd x)
    exact hfun ▸ (RCLike.ofRealCLM (K := 𝕜)).hasSum hsum_b.hasSum
  refine ⟨(∑' m, a m * ‖⟪e m, x⟫_𝕜‖ ^ 2) + (∑' m, b m * ‖⟪e m, x⟫_𝕜‖ ^ 2), ?_, ?_, ?_⟩
  · rw [RCLike.ofReal_add]; exact HasSum.even_add_odd (f := ψ) he ho
  · rw [← hsum_a.tsum_add hsum_b]
    calc A * ‖x‖ ^ 2 = ∑' m, A * ‖⟪e m, x⟫_𝕜‖ ^ 2 := by rw [tsum_mul_left, hb_tsum_norm_sq]
      _ ≤ ∑' m, (a m * ‖⟪e m, x⟫_𝕜‖ ^ 2 + b m * ‖⟪e m, x⟫_𝕜‖ ^ 2) :=
          hsumA.tsum_le_tsum (fun m ↦ by nlinarith [(hab m).1, sq_nonneg ‖⟪e m, x⟫_𝕜‖])
            (hsum_a.add hsum_b)
  · rw [← hsum_a.tsum_add hsum_b]
    calc ∑' m, (a m * ‖⟪e m, x⟫_𝕜‖ ^ 2 + b m * ‖⟪e m, x⟫_𝕜‖ ^ 2)
        ≤ ∑' m, B * ‖⟪e m, x⟫_𝕜‖ ^ 2 := (hsum_a.add hsum_b).tsum_le_tsum
          (fun m ↦ by nlinarith [(hab m).2, sq_nonneg ‖⟪e m, x⟫_𝕜‖]) hsumB
      _ = B * ‖x‖ ^ 2 := by rw [tsum_mul_left, hb_tsum_norm_sq]

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

@[simp] private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl
@[simp] private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma inner_vec2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_vec2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq]

private lemma vec2_ext_iff {u v : EuclideanSpace ℝ (Fin 2)} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ ?_⟩; ext i; fin_cases i <;> assumption

private lemma fin2_biframe_of_quad_bounds {f g : Fin 2 → EuclideanSpace ℝ (Fin 2)} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hquad : ∀ x : EuclideanSpace ℝ (Fin 2),
      A * (x 0 ^ 2 + x 1 ^ 2) ≤ ⟪f 0, x⟫_ℝ * ⟪x, g 0⟫_ℝ + ⟪f 1, x⟫_ℝ * ⟪x, g 1⟫_ℝ ∧
        ⟪f 0, x⟫_ℝ * ⟪x, g 0⟫_ℝ + ⟪f 1, x⟫_ℝ * ⟪x, g 1⟫_ℝ ≤ B * (x 0 ^ 2 + x 1 ^ 2)) :
    IsBiframeWithBounds ℝ f g A B := by
  rw [isBiframeWithBounds_iff]
  refine ⟨hA, hB, fun x ↦ ⟨⟪f 0, x⟫_ℝ * ⟪x, g 0⟫_ℝ + ⟪f 1, x⟫_ℝ * ⟪x, g 1⟫_ℝ, ?_, ?_, ?_⟩⟩
  · simpa only [Fin.sum_univ_two, RCLike.ofReal_real_eq_id, id_eq] using
      hasSum_fintype (fun i : Fin 2 ↦ ⟪f i, x⟫_ℝ * ⟪x, g i⟫_ℝ)
  · rw [norm_sq_vec2]; exact (hquad x).1
  · rw [norm_sq_vec2]; exact (hquad x).2

private lemma fin2_not_isBiframe_of_root {f g : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (hx1 : x₀ 1 ≠ 0)
    (hroot : ⟪f 0, x₀⟫_ℝ * ⟪x₀, g 0⟫_ℝ + ⟪f 1, x₀⟫_ℝ * ⟪x₀, g 1⟫_ℝ = 0) :
    ¬ IsBiframe ℝ f g := by
  rw [isBiframe_iff]; rintro ⟨A, B, hAB⟩
  obtain ⟨hA, _, hquad⟩ := isBiframeWithBounds_iff.mp hAB
  obtain ⟨S, hsum, hlo, _⟩ := hquad x₀
  have hfin : HasSum (fun i : Fin 2 ↦ ⟪f i, x₀⟫_ℝ * ⟪x₀, g i⟫_ℝ) 0 := by
    simpa only [Fin.sum_univ_two, hroot] using
      hasSum_fintype (fun i : Fin 2 ↦ ⟪f i, x₀⟫_ℝ * ⟪x₀, g i⟫_ℝ)
  have hS : S = 0 := hsum.unique hfin
  have hx0_ne : x₀ ≠ 0 := fun h0 ↦ hx1 (congr_arg (fun w ↦ w 1) h0)
  have hpos : 0 < A * ‖x₀‖ ^ 2 := mul_pos hA (sq_pos_of_pos (norm_pos_iff.mpr hx0_ne))
  linarith

private lemma fin2_isPairFrame_of_inv {f g : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    {T Tinv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hop : ∀ x, (∑ i : Fin 2, ⟪f i, x⟫_ℝ • g i) = T x)
    (hleft : ∀ x, Tinv (T x) = x) (hright : ∀ y, T (Tinv y) = y) :
    IsPairFrame ℝ f g := by
  rw [isPairFrame_iff_forall_summable_and_bijective]
  refine ⟨fun x ↦ (hasSum_fintype (fun i : Fin 2 ↦ ⟪f i, x⟫_ℝ • g i)).summable, ?_⟩
  have hfun : (fun x ↦ ∑' i : Fin 2, ⟪f i, x⟫_ℝ • g i) = T :=
    funext fun x ↦ (tsum_fintype _).trans (hop x)
  rw [hfun]; exact Function.bijective_iff_has_inverse.mpr ⟨Tinv, hleft, hright⟩

end Helpers

/-! ### Example 3.3(i)–(v): Separation of biframe, Bessel, frame, and Riesz properties -/

section Example35

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- First sequence `{e₀, 2e₁, (1/3)e₂, 4e₃, ...}` in Example 3.3(i). -/
noncomputable def example35IF (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  if Even k then RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k
  else RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k

/-- Definitional equation for `example35IF`. -/
theorem example_35_i_f_def (e : HilbertBasis ℕ 𝕜 H) :
    example35IF e = fun k ↦
      if Even k then RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k
      else RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k := by unfold example35IF; rfl

/-- Pointwise evaluation of `example35IF`. -/
@[simp] theorem example_35_i_f_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example35IF e k =
      if Even k then RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k
      else RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k := by unfold example35IF; rfl

/-- Second sequence `{2e₀, e₁, 4e₂, (1/3)e₃, ...}` in Example 3.3(i). -/
noncomputable def example35IG (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  if Even k then RCLike.ofReal (K := 𝕜) ((k + 2 : ℕ) : ℝ) • e k
  else RCLike.ofReal (K := 𝕜) ((k : ℝ)⁻¹) • e k

/-- Definitional equation for `example35IG`. -/
theorem example_35_i_g_def (e : HilbertBasis ℕ 𝕜 H) :
    example35IG e = fun k ↦
      if Even k then RCLike.ofReal (K := 𝕜) ((k + 2 : ℕ) : ℝ) • e k
      else RCLike.ofReal (K := 𝕜) ((k : ℝ)⁻¹) • e k := by unfold example35IG; rfl

/-- Pointwise evaluation of `example35IG`. -/
@[simp] theorem example_35_i_g_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example35IG e k =
      if Even k then RCLike.ofReal (K := 𝕜) ((k + 2 : ℕ) : ℝ) • e k
      else RCLike.ofReal (K := 𝕜) ((k : ℝ)⁻¹) • e k := by unfold example35IG; rfl

/-- `example35IF e` is not a Bessel family for any bound `B`. -/
theorem example_35_i_not_isBesselFamily_f (e : HilbertBasis ℕ 𝕜 H) (B : ℝ) :
    ¬ IsBesselFamily 𝕜 (example35IF e) B := by
  rw [isBesselFamily_iff]; rintro ⟨_, hB⟩
  obtain ⟨m, hm⟩ := exists_nat_gt B
  let n := 2 * m + 1
  obtain ⟨hsum, hle⟩ := hB (e n)
  have hodd : ¬ Even n := by simp [n]
  have hle_n := hsum.le_tsum n (fun _ _ ↦ sq_nonneg _)
  have hfn : example35IF e n = RCLike.ofReal (K := 𝕜) ((n + 1 : ℕ) : ℝ) • e n := by
    rw [example_35_i_f_apply, ite_eq_right_iff.mpr fun h ↦ (hodd h).elim]
  rw [hfn, norm_ofReal_smul_inner_sq, hb_inner_self, norm_one, one_pow, mul_one] at hle_n
  rw [hb_norm_sq, mul_one] at hle
  have hm' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hnB : B < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  nlinarith

/-- `example35IG e` is not a Bessel family for any bound `B`. -/
theorem example_35_i_not_isBesselFamily_g (e : HilbertBasis ℕ 𝕜 H) (B : ℝ) :
    ¬ IsBesselFamily 𝕜 (example35IG e) B := by
  rw [isBesselFamily_iff]; rintro ⟨_, hB⟩
  obtain ⟨m, hm⟩ := exists_nat_gt B
  let n := 2 * m
  obtain ⟨hsum, hle⟩ := hB (e n)
  have hle_n := hsum.le_tsum n (fun _ _ ↦ sq_nonneg _)
  have hgn : example35IG e n = RCLike.ofReal (K := 𝕜) ((n + 2 : ℕ) : ℝ) • e n := by
    rw [example_35_i_g_apply, ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul m)).elim]
  rw [hgn, norm_ofReal_smul_inner_sq, hb_inner_self, norm_one, one_pow, mul_one] at hle_n
  rw [hb_norm_sq, mul_one] at hle
  have hm' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
  have hn1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
  have hnB : B < ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
  nlinarith

private noncomputable def ex35_i_coeff (k : ℕ) : ℝ :=
  if Even k then ((k + 1 : ℕ) : ℝ)⁻¹ * ((k + 2 : ℕ) : ℝ)
  else ((k + 1 : ℕ) : ℝ) * ((k : ℝ)⁻¹)

private lemma ex35_i_coeff_bounds (k : ℕ) : 1 ≤ ex35_i_coeff k ∧ ex35_i_coeff k ≤ 2 := by
  by_cases hk : Even k
  · simp only [ex35_i_coeff, hk, ↓reduceIte]
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ hpos, div_le_iff₀ hpos]
    push_cast; constructor <;> linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  · simp only [ex35_i_coeff, hk, ↓reduceIte]
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hk Even.zero)
    have hpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, div_le_iff₀ hpos]; push_cast; constructor <;> linarith

/-- `(example35IF e, example35IG e)` is a `(1, 2)`-biframe on `H` (Example 3.3(i)). -/
theorem example_35_i_isBiframeWithBounds (e : HilbertBasis ℕ 𝕜 H) :
    IsBiframeWithBounds 𝕜 (example35IF e) (example35IG e) 1 2 :=
  diag_biframe_of_bounds e zero_lt_one (by norm_num) ex35_i_coeff_bounds fun x k ↦ by
    by_cases hk : Even k <;>
      simp only [example_35_i_f_apply, example_35_i_g_apply, ex35_i_coeff, hk, ↓reduceIte,
        inner_ofReal_smul_prod]

/-- First Bessel sequence `{e₀, (1/2)e₁, (1/3)e₂, ...}` in Example 3.3(ii). -/
noncomputable def example35IIF (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k

/-- Definitional equation for `example35IIF`. -/
theorem example_35_ii_f_def (e : HilbertBasis ℕ 𝕜 H) :
    example35IIF e = fun k ↦ RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k := by
  unfold example35IIF; rfl

/-- Pointwise evaluation of `example35IIF`. -/
@[simp] theorem example_35_ii_f_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example35IIF e k = RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k := by
  unfold example35IIF; rfl

/-- Second Bessel sequence `{0, e₀, 0, (1/2)e₁, ...}` in Example 3.3(ii). -/
noncomputable def example35IIG (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  if Even k then 0 else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)

/-- Definitional equation for `example35IIG`. -/
theorem example_35_ii_g_def (e : HilbertBasis ℕ 𝕜 H) :
    example35IIG e = fun k ↦
      if Even k then 0 else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2) := by
  unfold example35IIG; rfl

/-- Pointwise evaluation of `example35IIG`. -/
@[simp] theorem example_35_ii_g_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example35IIG e k =
      if Even k then 0 else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2) := by
  unfold example35IIG; rfl

/-- `example35IIF e` is a Bessel family with bound `1`. -/
theorem example_35_ii_isBesselFamily_f (e : HilbertBasis ℕ 𝕜 H) :
    IsBesselFamily 𝕜 (example35IIF e) 1 := by
  rw [isBesselFamily_iff]; refine ⟨zero_le_one, fun x ↦ ?_⟩
  have hle_term : ∀ k : ℕ, ‖⟪example35IIF e k, x⟫_𝕜‖ ^ 2 ≤ ‖⟪e k, x⟫_𝕜‖ ^ 2 := fun k ↦ by
    rw [example_35_ii_f_apply, norm_ofReal_smul_inner_sq]
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have hinv1 := inv_le_one_of_one_le₀ h1
    have hinv0 := inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
    have hsq1 : (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤ 1 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)).trans_eq (one_mul _)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_term (hb_summable_norm_sq e x)
  exact ⟨hsum, (hsum.tsum_le_tsum hle_term (hb_summable_norm_sq e x)).trans_eq
    (by rw [hb_tsum_norm_sq, one_mul])⟩

/-- `example35IIG e` is a Bessel family with bound `1`. -/
theorem example_35_ii_isBesselFamily_g (e : HilbertBasis ℕ 𝕜 H) :
    IsBesselFamily 𝕜 (example35IIG e) 1 := by
  rw [isBesselFamily_iff]; refine ⟨zero_le_one, fun x ↦ ?_⟩
  let φ : ℕ → ℝ := fun k ↦ ‖⟪example35IIG e k, x⟫_𝕜‖ ^ 2
  have heven_eq : (fun m : ℕ ↦ φ (2 * m)) = fun _ ↦ 0 := by
    funext m; dsimp only [φ]
    rw [example_35_ii_g_apply, ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul m)).elim]; simp
  have hodd_eq : (fun m : ℕ ↦ φ (2 * m + 1)) = fun m ↦ ‖⟪example35IIF e m, x⟫_𝕜‖ ^ 2 := by
    funext m; dsimp only [φ]
    have hodd : ¬ Even (2 * m + 1) := by simp
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [example_35_ii_g_apply, ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, hdiv,
      example_35_ii_f_apply]
  obtain ⟨hf_sum, hf_le⟩ := (isBesselFamily_iff.mp (example_35_ii_isBesselFamily_f e)).2 x
  have hall := HasSum.even_add_odd (f := φ) (by rw [heven_eq]; exact hasSum_zero)
    (by rw [hodd_eq]; exact hf_sum.hasSum)
  rw [zero_add] at hall
  exact ⟨hall.summable, hall.tsum_eq.symm ▸ hf_le⟩

/-- `(example35IIF e, example35IIG e)` is not a biframe (Example 3.3(ii)). -/
theorem example_35_ii_not_isBiframe (e : HilbertBasis ℕ 𝕜 H) :
    ¬ IsBiframe 𝕜 (example35IIF e) (example35IIG e) := by
  rw [isBiframe_iff]; rintro ⟨A, B, hAB⟩
  obtain ⟨hA, _, hquad⟩ := isBiframeWithBounds_iff.mp hAB
  obtain ⟨S, hsum, hlo, _⟩ := hquad (e 0)
  have hzero_term : (fun k : ℕ ↦ ⟪example35IIF e k, e 0⟫_𝕜 * ⟪e 0, example35IIG e k⟫_𝕜) =
      fun _ ↦ 0 := by
    funext k; by_cases hk : Even k
    · rw [example_35_ii_g_apply, ite_eq_left_iff.mpr fun h ↦ (h hk).elim, inner_zero_right,
        mul_zero]
    · by_cases hk1 : k = 1
      · subst hk1
        rw [example_35_ii_f_apply, inner_ofReal_smul_left,
          hb_inner_ne e (by decide : (1 : ℕ) ≠ 0), mul_zero, zero_mul]
      · have hk_ne0 : k ≠ 0 := by rintro rfl; exact hk Even.zero
        have hdiv_ne : k / 2 ≠ 0 := by omega
        rw [example_35_ii_g_apply, ite_eq_right_iff.mpr fun h ↦ (hk h).elim,
          inner_ofReal_smul_right, hb_inner_ne e hdiv_ne.symm, mul_zero, mul_zero]
  rw [hzero_term] at hsum
  have hS0 : S = 0 := (ofReal_eq_zero_iff (𝕜 := 𝕜) S).mp (hsum.unique hasSum_zero)
  rw [hb_norm_sq, mul_one, hS0] at hlo; linarith

/-- First frame sequence `{-(1/2)e₀, (1/2)e₀, e₁, e₂, ...}` in Example 3.3(iii). -/
noncomputable def example35IIIF (e : HilbertBasis ℕ 𝕜 H) : ℕ → H
  | 0 => RCLike.ofReal (K := 𝕜) (-(1 / 2 : ℝ)) • e 0
  | 1 => RCLike.ofReal (K := 𝕜) (1 / 2 : ℝ) • e 0
  | k + 2 => e (k + 1)

/-- Definitional equation for `example35IIIF`. -/
theorem example_35_iii_f_def (e : HilbertBasis ℕ 𝕜 H) :
    example35IIIF e = fun k ↦ match k with
      | 0 => RCLike.ofReal (K := 𝕜) (-(1 / 2 : ℝ)) • e 0
      | 1 => RCLike.ofReal (K := 𝕜) (1 / 2 : ℝ) • e 0
      | k + 2 => e (k + 1) := by
  unfold example35IIIF; funext k; cases k with | zero => rfl | succ k => cases k <;> rfl

@[simp] private lemma example_35_iii_f_zero (e : HilbertBasis ℕ 𝕜 H) :
    example35IIIF e 0 = RCLike.ofReal (K := 𝕜) (-(1 / 2 : ℝ)) • e 0 := by
  unfold example35IIIF; rfl
@[simp] private lemma example_35_iii_f_one (e : HilbertBasis ℕ 𝕜 H) :
    example35IIIF e 1 = RCLike.ofReal (K := 𝕜) (1 / 2 : ℝ) • e 0 := by
  unfold example35IIIF; rfl
@[simp] private lemma example_35_iii_f_add_two (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example35IIIF e (k + 2) = e (k + 1) := by unfold example35IIIF; rfl

/-- Second frame sequence `{e₀, e₀, e₁, e₂, ...}` in Example 3.3(iii). -/
noncomputable def example35IIIG (e : HilbertBasis ℕ 𝕜 H) : ℕ → H
  | 0 => e 0
  | 1 => e 0
  | k + 2 => e (k + 1)

/-- Definitional equation for `example35IIIG`. -/
theorem example_35_iii_g_def (e : HilbertBasis ℕ 𝕜 H) :
    example35IIIG e = fun k ↦ match k with
      | 0 => e 0
      | 1 => e 0
      | k + 2 => e (k + 1) := by
  unfold example35IIIG; funext k; cases k with | zero => rfl | succ k => cases k <;> rfl

@[simp] private lemma example_35_iii_g_zero (e : HilbertBasis ℕ 𝕜 H) :
    example35IIIG e 0 = e 0 := by unfold example35IIIG; rfl
@[simp] private lemma example_35_iii_g_one (e : HilbertBasis ℕ 𝕜 H) :
    example35IIIG e 1 = e 0 := by unfold example35IIIG; rfl
@[simp] private lemma example_35_iii_g_add_two (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example35IIIG e (k + 2) = e (k + 1) := by unfold example35IIIG; rfl

private lemma hb_tail_hasSum_norm_sq (e : HilbertBasis ℕ 𝕜 H) (x : H) :
    HasSum (fun k : ℕ ↦ ‖⟪e (k + 1), x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2 - ‖⟪e 0, x⟫_𝕜‖ ^ 2) := by
  simpa only [Finset.sum_range_one] using
    (hasSum_nat_add_iff' (f := fun k : ℕ ↦ ‖⟪e k, x⟫_𝕜‖ ^ 2) 1).mpr (hb_hasSum_norm_sq e x)

/-- `example35IIIF e` is a Hilbert frame with bounds `1 / 2` and `1`. -/
theorem example_35_iii_isHilbertFrame_f (e : HilbertBasis ℕ 𝕜 H) :
    IsHilbertFrame 𝕜 (example35IIIF e) (1 / 2) 1 := by
  rw [isHilbertFrame_iff]; refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  have hshift : HasSum (fun k : ℕ ↦ ‖⟪example35IIIF e (k + 2), x⟫_𝕜‖ ^ 2)
      (‖x‖ ^ 2 - ‖⟪e 0, x⟫_𝕜‖ ^ 2) := by
    simpa only [example_35_iii_f_add_two] using hb_tail_hasSum_norm_sq e x
  have hfull := (hasSum_nat_add_iff (f := fun k : ℕ ↦ ‖⟪example35IIIF e k, x⟫_𝕜‖ ^ 2) 2).mp
    hshift
  have hhead : (∑ i ∈ Finset.range 2, ‖⟪example35IIIF e i, x⟫_𝕜‖ ^ 2) =
      (1 / 2 : ℝ) * ‖⟪e 0, x⟫_𝕜‖ ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [example_35_iii_f_zero, example_35_iii_f_one, norm_ofReal_smul_inner_sq]; ring
  rw [hhead] at hfull
  have he0_le : ‖⟪e 0, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    ((hb_summable_norm_sq e x).le_tsum 0 (fun _ _ ↦ sq_nonneg _)).trans_eq (hb_tsum_norm_sq e x)
  refine ⟨hfull.summable, ?_, ?_⟩ <;> rw [hfull.tsum_eq] <;> linarith [sq_nonneg ‖⟪e 0, x⟫_𝕜‖]

/-- `example35IIIG e` is a Hilbert frame with bounds `1` and `2`. -/
theorem example_35_iii_isHilbertFrame_g (e : HilbertBasis ℕ 𝕜 H) :
    IsHilbertFrame 𝕜 (example35IIIG e) 1 2 := by
  rw [isHilbertFrame_iff]; refine ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
  have hshift : HasSum (fun k : ℕ ↦ ‖⟪example35IIIG e (k + 2), x⟫_𝕜‖ ^ 2)
      (‖x‖ ^ 2 - ‖⟪e 0, x⟫_𝕜‖ ^ 2) := by
    simpa only [example_35_iii_g_add_two] using hb_tail_hasSum_norm_sq e x
  have hfull := (hasSum_nat_add_iff (f := fun k : ℕ ↦ ‖⟪example35IIIG e k, x⟫_𝕜‖ ^ 2) 2).mp
    hshift
  have hhead : (∑ i ∈ Finset.range 2, ‖⟪example35IIIG e i, x⟫_𝕜‖ ^ 2) =
      2 * ‖⟪e 0, x⟫_𝕜‖ ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [example_35_iii_g_zero, example_35_iii_g_one]; ring
  rw [hhead] at hfull
  have he0_le : ‖⟪e 0, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    ((hb_summable_norm_sq e x).le_tsum 0 (fun _ _ ↦ sq_nonneg _)).trans_eq (hb_tsum_norm_sq e x)
  refine ⟨hfull.summable, ?_, ?_⟩ <;> rw [hfull.tsum_eq] <;> linarith [sq_nonneg ‖⟪e 0, x⟫_𝕜‖]

/-- `(example35IIIF e, example35IIIG e)` is not a biframe (Example 3.3(iii)). -/
theorem example_35_iii_not_isBiframe (e : HilbertBasis ℕ 𝕜 H) :
    ¬ IsBiframe 𝕜 (example35IIIF e) (example35IIIG e) := by
  rw [isBiframe_iff]; rintro ⟨A, B, hAB⟩
  obtain ⟨hA, _, hquad⟩ := isBiframeWithBounds_iff.mp hAB
  obtain ⟨S, hsum, hlo, _⟩ := hquad (e 0)
  let φ : ℕ → 𝕜 := fun k ↦ ⟪example35IIIF e k, e 0⟫_𝕜 * ⟪e 0, example35IIIG e k⟫_𝕜
  have htail : HasSum (fun k : ℕ ↦ φ (k + 2)) 0 := by
    have hzero : (fun k : ℕ ↦ φ (k + 2)) = fun _ ↦ 0 := by
      funext k; simp [φ, hb_inner_ne e (Nat.succ_ne_zero k)]
    rw [hzero]; exact hasSum_zero
  have hfull := (hasSum_nat_add_iff (f := φ) 2).mp htail
  have hhead : (∑ i ∈ Finset.range 2, φ i) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; dsimp only [φ]
    rw [example_35_iii_f_zero, example_35_iii_g_zero, example_35_iii_f_one, example_35_iii_g_one,
      inner_ofReal_smul_left, inner_ofReal_smul_left, hb_inner_self]
    simp
  rw [hhead, add_zero] at hfull
  have hS0 : S = 0 := (ofReal_eq_zero_iff (𝕜 := 𝕜) S).mp (hsum.unique hfull)
  rw [hb_norm_sq, mul_one, hS0] at hlo; linarith

/-- Translated Fourier Riesz basis `{T_{-1} e_k}_{k ∈ ℤ}` on `L²(AddCircle 1)` in Example
3.3(iv). -/
noncomputable def example35IVF (k : ℤ) :
    MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  fourierBasis (T := (1 : ℝ)) k

/-- Definitional equation for `example35IVF`. -/
theorem example_35_iv_f_def :
    example35IVF = fun k : ℤ ↦ fourierBasis (T := (1 : ℝ)) k := by unfold example35IVF; rfl

/-- Pointwise evaluation of `example35IVF`. -/
@[simp] theorem example_35_iv_f_apply (k : ℤ) :
    example35IVF k = fourierBasis (T := (1 : ℝ)) k := by unfold example35IVF; rfl

/-- Modulated Fourier Riesz basis `{E_1 e_k}_{k ∈ ℤ}` on `L²(AddCircle 1)` in Example
3.3(iv). -/
noncomputable def example35IVG (k : ℤ) :
    MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  fourierLp (T := (1 : ℝ)) ∞ 1 • fourierBasis (T := (1 : ℝ)) k

/-- Definitional equation for `example35IVG`. -/
theorem example_35_iv_g_def :
    example35IVG = fun k : ℤ ↦
      fourierLp (T := (1 : ℝ)) ∞ 1 • fourierBasis (T := (1 : ℝ)) k := by
  unfold example35IVG; rfl

/-- Pointwise evaluation of `example35IVG`. -/
@[simp] theorem example_35_iv_g_apply (k : ℤ) :
    example35IVG k = fourierLp (T := (1 : ℝ)) ∞ 1 • fourierBasis (T := (1 : ℝ)) k := by
  unfold example35IVG; rfl

/-- `example35IVF` is a Riesz basis with bounds `1` and `1`. -/
theorem example_35_iv_isRieszBasis_f : IsRieszBasis ℂ example35IVF 1 1 :=
  (fourierBasis (T := (1 : ℝ))).isRieszBasis

/-- `example35IVG` is a Riesz basis with bounds `1` and `1`. -/
theorem example_35_iv_isRieszBasis_g : IsRieszBasis ℂ example35IVG 1 1 := by
  have heq : example35IVG = (fourierBasis (T := (1 : ℝ))) ∘ Equiv.addLeft (1 : ℤ) := by
    funext k; rw [example_35_iv_g_apply]
    exact TauCeti.fourierLp_smul_fourierBasis (T := (1 : ℝ)) 1 k
  rw [heq]
  exact (isRieszBasis_comp_equiv_iff (Equiv.addLeft (1 : ℤ))).mpr
    (fourierBasis (T := (1 : ℝ))).isRieszBasis

/-- `(example35IVF, example35IVG)` is not a biframe (Example 3.3(iv)). -/
theorem example_35_iv_not_isBiframe : ¬ IsBiframe ℂ example35IVF example35IVG := by
  rw [isBiframe_iff]; rintro ⟨A, B, hAB⟩
  obtain ⟨hA, _, hquad⟩ := isBiframeWithBounds_iff.mp hAB
  let b := fourierBasis (T := (1 : ℝ))
  obtain ⟨S, hsum, hlo, _⟩ := hquad (b 1)
  have hzero_term :
      (fun k : ℤ ↦ ⟪example35IVF k, b 1⟫_ℂ * ⟪b 1, example35IVG k⟫_ℂ) = fun _ ↦ 0 := by
    funext k
    rw [example_35_iv_f_apply, example_35_iv_g_apply,
      TauCeti.fourierLp_smul_fourierBasis (T := (1 : ℝ)) 1 k]
    by_cases hk : k = 1
    · subst hk; rw [hb_inner_ne b (by decide : (1 : ℤ) ≠ 1 + 1), mul_zero]
    · rw [hb_inner_ne b hk, zero_mul]
  rw [hzero_term] at hsum
  have hS0 : S = 0 := (ofReal_eq_zero_iff (𝕜 := ℂ) S).mp (hsum.unique hasSum_zero)
  rw [hb_norm_sq, mul_one, hS0] at hlo; linarith

/-- Permuting an orthonormal basis by a non-identity bijection yields two orthonormal bases that
do not form a biframe (Example 3.3(v)). -/
theorem example_35_v_not_isBiframe {ι : Type*} (e : HilbertBasis ι 𝕜 H) {σ : ι ≃ ι}
    (hσ : ∃ j, σ j ≠ j) : ¬ IsBiframe 𝕜 e (e ∘ σ) := by
  rw [isBiframe_iff]; rintro ⟨A, B, hAB⟩
  obtain ⟨hA, _, hquad⟩ := isBiframeWithBounds_iff.mp hAB
  obtain ⟨j, hj⟩ := hσ
  obtain ⟨S, hsum, hlo, _⟩ := hquad (e j)
  have hzero_term : (fun k : ι ↦ ⟪e k, e j⟫_𝕜 * ⟪e j, (e ∘ σ) k⟫_𝕜) = fun _ ↦ 0 := by
    funext k; by_cases hk : k = j
    · subst hk; simp [hb_inner_ne e hj.symm]
    · simp [hb_inner_ne e hk]
  rw [hzero_term] at hsum
  have hS0 : S = 0 := (ofReal_eq_zero_iff (𝕜 := 𝕜) S).mp (hsum.unique hasSum_zero)
  rw [hb_norm_sq, mul_one, hS0] at hlo; linarith

end Example35

/-! ### Example 3.4 (corrected): A pair frame on `ℝ²` that is not a biframe -/

section Example37

/-- First family `{(1, 2), (8 / 7, 4)}` on `ℝ²` in Example 3.4. -/
noncomputable def example37F : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 2], WithLp.toLp 2 ![8 / 7, 4]]

/-- Definitional equation for `example37F`. -/
theorem example_37_f_def :
    example37F = ![WithLp.toLp 2 ![1, 2], WithLp.toLp 2 ![8 / 7, 4]] := by
  unfold example37F; rfl

/-- Corrected second family `{(-1, 175 / 21), (7 / 4, -14 / 3)}` on `ℝ²` in Example 3.4. -/
noncomputable def example37GCorrected : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-1, 175 / 21], WithLp.toLp 2 ![7 / 4, -14 / 3]]

/-- Definitional equation for `example37GCorrected`. -/
theorem example_37_g_corrected_def :
    example37GCorrected =
      ![WithLp.toLp 2 ![-1, 175 / 21], WithLp.toLp 2 ![7 / 4, -14 / 3]] := by
  unfold example37GCorrected; rfl

/-- `(example37F, example37GCorrected)` is a pair frame on `ℝ²` (Example 3.4). -/
theorem example_37_isPairFrame : IsPairFrame ℝ example37F example37GCorrected := by
  refine fin2_isPairFrame_of_inv
    (T := fun x ↦ vec2 (x 0 + 5 * x 1) (3 * x 0 - 2 * x 1))
    (Tinv := fun y ↦ vec2 ((2 * y 0 + 5 * y 1) / 17) ((3 * y 0 - y 1) / 17))
    (fun x ↦ ?_) (fun x ↦ ?_) (fun y ↦ ?_)
  · rw [Fin.sum_univ_two, vec2_ext_iff, example_37_f_def, example_37_g_corrected_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, inner_vec2, vec2_zero, vec2_one]
    constructor <;> ring
  · rw [vec2_ext_iff]; simp only [vec2_zero, vec2_one]; constructor <;> ring
  · rw [vec2_ext_iff]; simp only [vec2_zero, vec2_one]; constructor <;> ring

/-- `(example37F, example37GCorrected)` is not a biframe on `ℝ²` (Example 3.4). -/
theorem example_37_not_isBiframe : ¬ IsBiframe ℝ example37F example37GCorrected := by
  refine fin2_not_isBiframe_of_root (vec2 (-4 + 3 * Real.sqrt 2) 1) (by simp) ?_
  have hpoly : ⟪example37F 0, vec2 (-4 + 3 * Real.sqrt 2) 1⟫_ℝ *
      ⟪vec2 (-4 + 3 * Real.sqrt 2) 1, example37GCorrected 0⟫_ℝ +
      ⟪example37F 1, vec2 (-4 + 3 * Real.sqrt 2) 1⟫_ℝ *
      ⟪vec2 (-4 + 3 * Real.sqrt 2) 1, example37GCorrected 1⟫_ℝ =
      (-4 + 3 * Real.sqrt 2) ^ 2 - 2 * 1 ^ 2 + 8 * (-4 + 3 * Real.sqrt 2) * 1 := by
    rw [example_37_f_def, example_37_g_corrected_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_vec2, vec2_zero, vec2_one]; ring
  rw [hpoly]; linear_combination 9 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

end Example37

/-! ### Example 4.5: Non-self-adjoint positive-form matrix operator on `ℝ²` -/

section Example42

/-- The real `2 × 2` matrix operator `[[1, 3], [2, 8]]` on `ℝ²` from Example 4.5. -/
noncomputable def example42Op : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin !![(1 : ℝ), 3; 2, 8]).toContinuousLinearMap

/-- Definitional equation for `example42Op`. -/
theorem example_42_op_def :
    example42Op = (Matrix.toEuclideanLin !![(1 : ℝ), 3; 2, 8]).toContinuousLinearMap := by
  unfold example42Op; rfl

/-- Pointwise evaluation of `example42Op`. -/
@[simp] theorem example_42_op_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example42Op x = WithLp.toLp 2 ![x 0 + 3 * x 1, 2 * x 0 + 8 * x 1] := by
  rw [example_42_op_def, vec2_ext_iff]
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The quadratic form `⟪example42Op x, x⟫_ℝ` is nonnegative for every `x : ℝ²`. -/
theorem example_42_op_inner_self_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ⟪example42Op x, x⟫_ℝ := by
  rw [example_42_op_apply, inner_vec2]
  have hid : (x 0 + 3 * x 1) * x 0 + (2 * x 0 + 8 * x 1) * x 1 =
      (x 0 + (5 / 2 : ℝ) * x 1) ^ 2 + (7 / 4 : ℝ) * x 1 ^ 2 := by ring
  change 0 ≤ (x 0 + 3 * x 1) * x 0 + (2 * x 0 + 8 * x 1) * x 1; rw [hid]; positivity

/-- The quadratic form `⟪example42Op x, x⟫_ℝ` is strictly positive for every `x ≠ 0`. -/
theorem example_42_op_inner_self_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < ⟪example42Op x, x⟫_ℝ := by
  rw [example_42_op_apply, inner_vec2]
  have hid : (x 0 + 3 * x 1) * x 0 + (2 * x 0 + 8 * x 1) * x 1 =
      (x 0 + (5 / 2 : ℝ) * x 1) ^ 2 + (7 / 4 : ℝ) * x 1 ^ 2 := by ring
  change 0 < (x 0 + 3 * x 1) * x 0 + (2 * x 0 + 8 * x 1) * x 1; rw [hid]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (vec2_ext_iff.mpr ⟨h0, hx1⟩)
    rw [hx1]; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]; positivity
  · have h1 : 0 < (7 / 4 : ℝ) * x 1 ^ 2 := by positivity
    linarith [sq_nonneg (x 0 + (5 / 2 : ℝ) * x 1)]

/-- `example42Op` is not self-adjoint on `ℝ²` (Example 4.5). -/
theorem example_42_op_not_isSelfAdjoint : ¬ IsSelfAdjoint example42Op := by
  intro hsa
  have hadj := ContinuousLinearMap.adjoint_inner_left example42Op (vec2 1 0) (vec2 0 1)
  rw [hsa.adjoint_eq] at hadj
  simp only [example_42_op_apply, inner_vec2, vec2_zero, vec2_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hadj
  norm_num at hadj

/-- Because Mathlib's `ContinuousLinearMap.IsPositive` requires symmetry (`IsSelfAdjoint`),
`example42Op` does not satisfy `ContinuousLinearMap.IsPositive`. -/
theorem example_42_op_not_isPositive : ¬ example42Op.IsPositive :=
  fun hpos ↦ example_42_op_not_isSelfAdjoint hpos.isSelfAdjoint

end Example42

/-! ### Example 4.7(i)–(ii): Frame/non-frame and Bessel/non-Bessel biframe pairs -/

section Example41

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Unconditional frame sequence `{e₀, e₀, e₁, (1/2)e₁, e₂, (1/3)e₂, ...}` repairing
Example 4.7(i). -/
noncomputable def example41IF (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  if Even k then e (k / 2)
  else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)

/-- Definitional equation for `example41IF`. -/
theorem example_41_i_f_def (e : HilbertBasis ℕ 𝕜 H) :
    example41IF e = fun k ↦
      if Even k then e (k / 2)
      else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2) := by
  unfold example41IF; rfl

/-- Pointwise evaluation of `example41IF`. -/
@[simp] theorem example_41_i_f_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example41IF e k =
      if Even k then e (k / 2)
      else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2) := by
  unfold example41IF; rfl

/-- Compensating non-frame sequence `{e₀, 0, (1/2)e₁, (3/2)e₁, ...}` repairing
Example 4.7(i). -/
noncomputable def example41IG (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  if Even k then RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)
  else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ) - ((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)

/-- Definitional equation for `example41IG`. -/
theorem example_41_i_g_def (e : HilbertBasis ℕ 𝕜 H) :
    example41IG e = fun k ↦
      if Even k then RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)
      else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ) - ((k / 2 + 1 : ℕ) : ℝ)⁻¹) •
        e (k / 2) := by unfold example41IG; rfl

/-- Pointwise evaluation of `example41IG`. -/
@[simp] theorem example_41_i_g_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example41IG e k =
      if Even k then RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)
      else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ) - ((k / 2 + 1 : ℕ) : ℝ)⁻¹) •
        e (k / 2) := by unfold example41IG; rfl

/-- `example41IF e` is a Hilbert frame with bounds `1` and `2`. -/
theorem example_41_i_isHilbertFrame_f (e : HilbertBasis ℕ 𝕜 H) :
    IsHilbertFrame 𝕜 (example41IF e) 1 2 := by
  rw [isHilbertFrame_iff]; refine ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
  let φ : ℕ → ℝ := fun k ↦ ‖⟪example41IF e k, x⟫_𝕜‖ ^ 2
  have heven_eq : (fun m : ℕ ↦ φ (2 * m)) = fun m ↦ ‖⟪e m, x⟫_𝕜‖ ^ 2 := by
    funext m; dsimp only [φ]
    have hdiv : (2 * m) / 2 = m := by omega
    rw [example_41_i_f_apply, ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul m)).elim, hdiv]
  obtain ⟨hf_sum, hf_le⟩ := (isBesselFamily_iff.mp (example_35_ii_isBesselFamily_f e)).2 x
  have hodd_eq : (fun m : ℕ ↦ φ (2 * m + 1)) = fun m ↦ ‖⟪example35IIF e m, x⟫_𝕜‖ ^ 2 := by
    funext m; dsimp only [φ]
    have hodd : ¬ Even (2 * m + 1) := by simp
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [example_41_i_f_apply, ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, hdiv,
      example_35_ii_f_apply]
  have hall := HasSum.even_add_odd (f := φ) (by rw [heven_eq]; exact hb_hasSum_norm_sq e x)
    (by rw [hodd_eq]; exact hf_sum.hasSum)
  have hnn : 0 ≤ ∑' m, ‖⟪example35IIF e m, x⟫_𝕜‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  refine ⟨hall.summable, ?_, ?_⟩ <;> rw [hall.tsum_eq] <;> linarith

/-- `example41IG e` is not a Bessel family (hence not a frame). -/
theorem example_41_i_not_isBesselFamily_g (e : HilbertBasis ℕ 𝕜 H) (B : ℝ) :
    ¬ IsBesselFamily 𝕜 (example41IG e) B := by
  rw [isBesselFamily_iff]; rintro ⟨_, hB⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max B 1)
  have hmB : B < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hm1 : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  let n := 2 * m + 1
  obtain ⟨hsum, hle⟩ := hB (e m)
  have hodd : ¬ Even n := by simp [n]
  have hdiv : n / 2 = m := by omega
  have hinv_le : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 1))
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hle_n := hsum.le_tsum n (fun _ _ ↦ sq_nonneg _)
  have hgn : example41IG e n =
      RCLike.ofReal (K := 𝕜) (((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)⁻¹) • e m := by
    rw [example_41_i_g_apply, ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, hdiv]
  rw [hgn, norm_ofReal_smul_inner_sq, hb_inner_self, norm_one, one_pow, mul_one] at hle_n
  rw [hb_norm_sq, mul_one] at hle; nlinarith

/-- `(example41IF e, example41IG e)` is a `(1, 2)`-biframe on `H` (Example 4.7(i)
repaired). -/
theorem example_41_i_isBiframeWithBounds (e : HilbertBasis ℕ 𝕜 H) :
    IsBiframeWithBounds 𝕜 (example41IF e) (example41IG e) 1 2 := by
  let a : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ)⁻¹
  let b : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)⁻¹)
  have ha : ∀ m : ℕ, 0 ≤ a m ∧ a m ≤ 2 := fun m ↦
    ⟨inv_nonneg.mpr (by positivity),
      (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 1))).trans (by norm_num)⟩
  have hb : ∀ m : ℕ, 0 ≤ b m ∧ b m ≤ 2 := fun m ↦ by
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
    have hinv1 := inv_le_one_of_one_le₀ hm1
    have hid : b m = 1 - (((m + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
      dsimp only [b]; rw [mul_sub, inv_mul_cancel₀ (by positivity), sq]
    exact ⟨mul_nonneg (inv_nonneg.mpr (by positivity)) (by linarith),
      hid ▸ by nlinarith [sq_nonneg (((m + 1 : ℕ) : ℝ)⁻¹)]⟩
  refine even_odd_biframe_of_bounds e zero_lt_one (by norm_num) ha hb (fun m ↦ ?_)
    (fun x m ↦ ?_) (fun x m ↦ ?_)
  · dsimp only [a, b]; rw [mul_sub, inv_mul_cancel₀ (by positivity)]
    have hinv0 : 0 ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
    have hinv1 : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 1))
    constructor <;> nlinarith
  · have hev : Even (2 * m) := even_two_mul m
    have hdiv : (2 * m) / 2 = m := by omega
    have hf2 : example41IF e (2 * m) = RCLike.ofReal (K := 𝕜) 1 • e m := by
      rw [example_41_i_f_apply, ite_eq_left_iff.mpr fun h ↦ (h hev).elim, hdiv, RCLike.ofReal_one,
        one_smul]
    have hg2 : example41IG e (2 * m) = RCLike.ofReal (K := 𝕜) (a m) • e m := by
      rw [example_41_i_g_apply, ite_eq_left_iff.mpr fun h ↦ (h hev).elim, hdiv]
    rw [hf2, hg2, inner_ofReal_smul_prod, one_mul]
  · have hodd : ¬ Even (2 * m + 1) := by simp
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [example_41_i_f_apply, example_41_i_g_apply,
      ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, ite_eq_right_iff.mpr fun h ↦ (hodd h).elim,
      hdiv, inner_ofReal_smul_prod]

/-- Parseval-normalized companion sequence `{e₀, 0, (1/2)e₁, e₁, (1/3)e₂, 2e₂, ...}` forming a
Parseval biframe with `example41IF e`. -/
noncomputable def example41IGParseval (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  if Even k then RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)
  else RCLike.ofReal (K := 𝕜) ((k / 2 : ℕ) : ℝ) • e (k / 2)

/-- Definitional equation for `example41IGParseval`. -/
theorem example_41_i_g_parseval_def (e : HilbertBasis ℕ 𝕜 H) :
    example41IGParseval e = fun k ↦
      if Even k then RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)
      else RCLike.ofReal (K := 𝕜) ((k / 2 : ℕ) : ℝ) • e (k / 2) := by
  unfold example41IGParseval; rfl

/-- Pointwise evaluation of `example41IGParseval`. -/
@[simp] theorem example_41_i_g_parseval_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example41IGParseval e k =
      if Even k then RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)
      else RCLike.ofReal (K := 𝕜) ((k / 2 : ℕ) : ℝ) • e (k / 2) := by
  unfold example41IGParseval; rfl

/-- `(example41IF e, example41IGParseval e)` is a Parseval biframe on `H`. -/
theorem example_41_i_isParsevalBiframe (e : HilbertBasis ℕ 𝕜 H) :
    IsParsevalBiframe 𝕜 (example41IF e) (example41IGParseval e) := by
  rw [isParsevalBiframe_iff]
  let a : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ)⁻¹
  let b : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ)⁻¹ * (m : ℝ)
  have hab_eq : ∀ m : ℕ, a m + b m = 1 := fun m ↦ by
    dsimp only [a, b]
    have h1 : ((m + 1 : ℕ) : ℝ)⁻¹ * (1 + (m : ℝ)) = 1 := by
      have hc : (1 : ℝ) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hc, inv_mul_cancel₀ (by positivity)]
    linarith
  have ha : ∀ m : ℕ, 0 ≤ a m ∧ a m ≤ 1 := fun m ↦
    ⟨inv_nonneg.mpr (by positivity),
      inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 1))⟩
  have hb : ∀ m : ℕ, 0 ≤ b m ∧ b m ≤ 1 := fun m ↦
    ⟨mul_nonneg (ha m).1 (by positivity), by linarith [(ha m).1, hab_eq m]⟩
  refine even_odd_biframe_of_bounds e zero_lt_one zero_lt_one ha hb
    (fun m ↦ ⟨(hab_eq m).ge, (hab_eq m).le⟩) (fun x m ↦ ?_) (fun x m ↦ ?_)
  · have hev : Even (2 * m) := even_two_mul m
    have hdiv : (2 * m) / 2 = m := by omega
    have hf2 : example41IF e (2 * m) = RCLike.ofReal (K := 𝕜) 1 • e m := by
      rw [example_41_i_f_apply, ite_eq_left_iff.mpr fun h ↦ (h hev).elim, hdiv, RCLike.ofReal_one,
        one_smul]
    have hg2 : example41IGParseval e (2 * m) = RCLike.ofReal (K := 𝕜) (a m) • e m := by
      rw [example_41_i_g_parseval_apply, ite_eq_left_iff.mpr fun h ↦ (h hev).elim, hdiv]
    rw [hf2, hg2, inner_ofReal_smul_prod, one_mul]
  · have hodd : ¬ Even (2 * m + 1) := by simp
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [example_41_i_f_apply, example_41_i_g_parseval_apply,
      ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, ite_eq_right_iff.mpr fun h ↦ (hodd h).elim,
      hdiv, inner_ofReal_smul_prod]

/-- Bessel sequence `{e₀, (1/2)e₁, e₂, (1/4)e₃, e₄, ...}` in Example 4.7(ii). -/
noncomputable def example41IIF (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  if Even k then e k else RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k

/-- Definitional equation for `example41IIF`. -/
theorem example_41_ii_f_def (e : HilbertBasis ℕ 𝕜 H) :
    example41IIF e = fun k ↦
      if Even k then e k else RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k := by
  unfold example41IIF; rfl

/-- Pointwise evaluation of `example41IIF`. -/
@[simp] theorem example_41_ii_f_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example41IIF e k =
      if Even k then e k else RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k := by
  unfold example41IIF; rfl

/-- Non-Bessel sequence `{e₀, 2e₁, e₂, 4e₃, e₄, ...}` in Example 4.7(ii). -/
noncomputable def example41IIG (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  if Even k then e k else RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k

/-- Definitional equation for `example41IIG`. -/
theorem example_41_ii_g_def (e : HilbertBasis ℕ 𝕜 H) :
    example41IIG e = fun k ↦
      if Even k then e k else RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k := by
  unfold example41IIG; rfl

/-- Pointwise evaluation of `example41IIG`. -/
@[simp] theorem example_41_ii_g_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example41IIG e k =
      if Even k then e k else RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k := by
  unfold example41IIG; rfl

/-- `example41IIF e` is a Bessel family with bound `1`. -/
theorem example_41_ii_isBesselFamily_f (e : HilbertBasis ℕ 𝕜 H) :
    IsBesselFamily 𝕜 (example41IIF e) 1 := by
  rw [isBesselFamily_iff]; refine ⟨zero_le_one, fun x ↦ ?_⟩
  have hle_term : ∀ k : ℕ, ‖⟪example41IIF e k, x⟫_𝕜‖ ^ 2 ≤ ‖⟪e k, x⟫_𝕜‖ ^ 2 := fun k ↦ by
    by_cases hk : Even k
    · simp [example_41_ii_f_apply, hk]
    · simp only [example_41_ii_f_apply, hk, ↓reduceIte, norm_ofReal_smul_inner_sq]
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      have hinv1 := inv_le_one_of_one_le₀ h1
      have hinv0 := inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
      have hsq1 : (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤ 1 := by nlinarith
      exact (mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)).trans_eq (one_mul _)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_term (hb_summable_norm_sq e x)
  exact ⟨hsum, (hsum.tsum_le_tsum hle_term (hb_summable_norm_sq e x)).trans_eq
    (by rw [hb_tsum_norm_sq, one_mul])⟩

/-- `example41IIG e` is not a Bessel family for any bound `B`. -/
theorem example_41_ii_not_isBesselFamily_g (e : HilbertBasis ℕ 𝕜 H) (B : ℝ) :
    ¬ IsBesselFamily 𝕜 (example41IIG e) B := by
  rw [isBesselFamily_iff]; rintro ⟨_, hB⟩
  obtain ⟨m, hm⟩ := exists_nat_gt B
  have hodd : ¬ Even (2 * m + 1) := by simp
  obtain ⟨hsum, hle⟩ := hB (e (2 * m + 1))
  have hle_m := hsum.le_tsum (2 * m + 1) (fun _ _ ↦ sq_nonneg _)
  rw [example_41_ii_g_apply, ite_eq_right_iff.mpr fun h ↦ (hodd h).elim,
    norm_ofReal_smul_inner_sq, hb_inner_self, norm_one, one_pow, mul_one] at hle_m
  rw [hb_norm_sq, mul_one] at hle
  have hm1 : (1 : ℝ) ≤ ((2 * m + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m + 2)
  have hmB : B < ((2 * m + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
  nlinarith

/-- `(example41IIF e, example41IIG e)` is a Parseval biframe on `H`
(Example 4.7(ii)). -/
theorem example_41_ii_isParsevalBiframe (e : HilbertBasis ℕ 𝕜 H) :
    IsParsevalBiframe 𝕜 (example41IIF e) (example41IIG e) := by
  rw [isParsevalBiframe_iff]
  refine diag_biframe_of_bounds e zero_lt_one zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩) fun x k ↦ ?_
  by_cases hk : Even k
  · have h1 : e k = RCLike.ofReal (K := 𝕜) 1 • e k := by rw [RCLike.ofReal_one, one_smul]
    simp only [example_41_ii_f_apply, example_41_ii_g_apply, hk, ↓reduceIte]
    conv_lhs => rw [h1, inner_ofReal_smul_prod, one_mul]
  · simp only [example_41_ii_f_apply, example_41_ii_g_apply, hk, ↓reduceIte,
      inner_ofReal_smul_prod, inv_mul_cancel₀ (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)]

end Example41

/-! ### Section 6 Examples (6.6(ii), 6.9, `(Q_4)`, 6.12, and 6.13) -/

section Section6Examples

/-- Standard orthonormal basis `{(1, 0), (0, 1)}` of `ℝ²` in Example 6.6(ii). -/
noncomputable def example71IIE : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- Definitional equation for `example71IIE`. -/
theorem example_71_ii_e_def :
    example71IIE = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] := by
  unfold example71IIE; rfl

/-- Non-orthonormal b-Riesz basis `{(3, -1), (-1, 2)}` of `ℝ²` in Example 6.6(ii). -/
noncomputable def example71IIF : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![3, -1], WithLp.toLp 2 ![-1, 2]]

/-- Definitional equation for `example71IIF`. -/
theorem example_71_ii_f_def :
    example71IIF = ![WithLp.toLp 2 ![3, -1], WithLp.toLp 2 ![-1, 2]] := by
  unfold example71IIF; rfl

/-- `(example71IIE, example71IIF)` is a `(1, 4)`-biframe on `ℝ²` (Example 6.6(ii)). -/
theorem example_71_ii_isBiframeWithBounds :
    IsBiframeWithBounds ℝ example71IIE example71IIF 1 4 := by
  refine fin2_biframe_of_quad_bounds zero_lt_one (by norm_num) fun x ↦ ?_
  have hpoly : ⟪example71IIE 0, x⟫_ℝ * ⟪x, example71IIF 0⟫_ℝ +
      ⟪example71IIE 1, x⟫_ℝ * ⟪x, example71IIF 1⟫_ℝ =
      3 * x 0 ^ 2 - 2 * x 0 * x 1 + 2 * x 1 ^ 2 := by
    rw [example_71_ii_e_def, example_71_ii_f_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_vec2]; ring
  rw [hpoly]
  exact ⟨by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)],
    by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]⟩

/-- `example71IIF` is not orthonormal (`‖f 0‖² = 10 ≠ 1`). -/
theorem example_71_ii_not_orthonormal_f : ¬ Orthonormal ℝ example71IIF := by
  intro horth
  have hsq : ‖example71IIF 0‖ ^ 2 = 1 := by rw [horth.1 0, one_pow]
  rw [norm_sq_vec2, example_71_ii_f_def] at hsq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq; norm_num at hsq

/-- First orthonormal basis `{(1, 0), (0, 1)}` of `ℝ²` in Example 6.9. -/
noncomputable def example54E : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- Definitional equation for `example54E`. -/
theorem example_54_e_def :
    example54E = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] := by
  unfold example54E; rfl

/-- Second orthonormal basis `{(0, 1), (1, 0)}` of `ℝ²` in Example 6.9. -/
noncomputable def example54Delta : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0]]

/-- Definitional equation for `example54Delta`. -/
theorem example_54_delta_def :
    example54Delta = ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0]] := by
  unfold example54Delta; rfl

/-- Riesz basis `{(0, 1), (1, 1)}` of `ℝ²` in Example 6.9. -/
noncomputable def example54F : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]

/-- Definitional equation for `example54F`. -/
theorem example_54_f_def :
    example54F = ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]] := by
  unfold example54F; rfl

/-- `(example54E, example54F)` is a pair frame on `ℝ²` (Example 6.9). -/
theorem example_54_isPairFrame_e : IsPairFrame ℝ example54E example54F := by
  refine fin2_isPairFrame_of_inv
    (T := fun x ↦ vec2 (x 1) (x 0 + x 1))
    (Tinv := fun y ↦ vec2 (y 1 - y 0) (y 0))
    (fun x ↦ ?_) (fun x ↦ ?_) (fun y ↦ ?_)
  · rw [Fin.sum_univ_two, vec2_ext_iff, example_54_e_def, example_54_f_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, inner_vec2, vec2_zero, vec2_one]
    constructor <;> ring
  · rw [vec2_ext_iff]; simp [vec2]
  · rw [vec2_ext_iff]; simp [vec2]

/-- `(example54Delta, example54F)` is also a pair frame on `ℝ²` (Example 6.9). -/
theorem example_54_isPairFrame_delta : IsPairFrame ℝ example54Delta example54F := by
  refine fin2_isPairFrame_of_inv
    (T := fun x ↦ vec2 (x 0) (x 1 + x 0))
    (Tinv := fun y ↦ vec2 (y 0) (y 1 - y 0))
    (fun x ↦ ?_) (fun x ↦ ?_) (fun y ↦ ?_)
  · rw [Fin.sum_univ_two, vec2_ext_iff, example_54_delta_def, example_54_f_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, inner_vec2, vec2_zero, vec2_one]
    constructor <;> ring
  · rw [vec2_ext_iff]; simp [vec2]
  · rw [vec2_ext_iff]; simp [vec2]

/-- Standard orthonormal basis `{(1, 0), (0, 1)}` of `ℝ²` in the `(Q_4)` example. -/
noncomputable def exampleQ4E : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- Definitional equation for `exampleQ4E`. -/
theorem example_q4_e_def :
    exampleQ4E = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] := by
  unfold exampleQ4E; rfl

/-- First b-Riesz basis `{(3, 1), (1, 1)}` of `ℝ²` in the `(Q_4)` example. -/
noncomputable def exampleQ4F : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![3, 1], WithLp.toLp 2 ![1, 1]]

/-- Definitional equation for `exampleQ4F`. -/
theorem example_q4_f_def :
    exampleQ4F = ![WithLp.toLp 2 ![3, 1], WithLp.toLp 2 ![1, 1]] := by
  unfold exampleQ4F; rfl

/-- Second b-Riesz basis `{(2, -1), (-1, 1)}` of `ℝ²` in the `(Q_4)` example. -/
noncomputable def exampleQ4G : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![2, -1], WithLp.toLp 2 ![-1, 1]]

/-- Definitional equation for `exampleQ4G`. -/
theorem example_q4_g_def :
    exampleQ4G = ![WithLp.toLp 2 ![2, -1], WithLp.toLp 2 ![-1, 1]] := by
  unfold exampleQ4G; rfl

/-- `(exampleQ4E, exampleQ4F)` is a `(1 / 2, 4)`-biframe on `ℝ²` (`(Q_4)` example). -/
theorem example_q4_isBiframeWithBounds_ef :
    IsBiframeWithBounds ℝ exampleQ4E exampleQ4F (1 / 2) 4 := by
  refine fin2_biframe_of_quad_bounds (by norm_num) (by norm_num) fun x ↦ ?_
  have hpoly : ⟪exampleQ4E 0, x⟫_ℝ * ⟪x, exampleQ4F 0⟫_ℝ +
      ⟪exampleQ4E 1, x⟫_ℝ * ⟪x, exampleQ4F 1⟫_ℝ =
      3 * x 0 ^ 2 + 2 * x 0 * x 1 + x 1 ^ 2 := by
    rw [example_q4_e_def, example_q4_f_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_vec2]; ring
  rw [hpoly]
  exact ⟨by nlinarith [sq_nonneg (x 0 + (1 / 2 : ℝ) * x 1), sq_nonneg (x 0)],
    by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]⟩

/-- `(exampleQ4E, exampleQ4G)` is a `(1 / 4, 3)`-biframe on `ℝ²` (`(Q_4)` example). -/
theorem example_q4_isBiframeWithBounds_eg :
    IsBiframeWithBounds ℝ exampleQ4E exampleQ4G (1 / 4) 3 := by
  refine fin2_biframe_of_quad_bounds (by norm_num) (by norm_num) fun x ↦ ?_
  have hpoly : ⟪exampleQ4E 0, x⟫_ℝ * ⟪x, exampleQ4G 0⟫_ℝ +
      ⟪exampleQ4E 1, x⟫_ℝ * ⟪x, exampleQ4G 1⟫_ℝ =
      2 * x 0 ^ 2 - 2 * x 0 * x 1 + x 1 ^ 2 := by
    rw [example_q4_e_def, example_q4_g_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_vec2]; ring
  rw [hpoly]
  exact ⟨by nlinarith [sq_nonneg (x 1 - (4 / 3 : ℝ) * x 0), sq_nonneg (x 0)],
    by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]⟩

/-- Two b-Riesz bases need not form a biframe: `(exampleQ4F, exampleQ4G)` vanishes at
`(1, 5)` (`(Q_4)` example). -/
theorem example_q4_not_isBiframe_fg : ¬ IsBiframe ℝ exampleQ4F exampleQ4G := by
  refine fin2_not_isBiframe_of_root (vec2 1 5) (by simp) ?_
  rw [example_q4_f_def, example_q4_g_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_vec2, vec2_zero, vec2_one]; norm_num

section Example58

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Unbounded sequence `{(k + 1) e_k}` in Example 6.12. -/
noncomputable def example58F (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k

/-- Definitional equation for `example58F`. -/
theorem example_58_f_def (e : HilbertBasis ℕ 𝕜 H) :
    example58F e = fun k ↦ RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k := by
  unfold example58F; rfl

/-- Pointwise evaluation of `example58F`. -/
@[simp] theorem example_58_f_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example58F e k = RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k := by
  unfold example58F; rfl

/-- Sequence `{(k + 1)⁻¹ e_k}` not bounded below in Example 6.12. -/
noncomputable def example58G (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k

/-- Definitional equation for `example58G`. -/
theorem example_58_g_def (e : HilbertBasis ℕ 𝕜 H) :
    example58G e = fun k ↦ RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k := by
  unfold example58G; rfl

/-- Pointwise evaluation of `example58G`. -/
@[simp] theorem example_58_g_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example58G e k = RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k := by
  unfold example58G; rfl

/-- `(example58F e, example58G e)` is a Parseval biframe on `H` (Example 6.12). -/
theorem example_58_isParsevalBiframe (e : HilbertBasis ℕ 𝕜 H) :
    IsParsevalBiframe 𝕜 (example58F e) (example58G e) := by
  rw [isParsevalBiframe_iff]
  exact diag_biframe_of_bounds e zero_lt_one zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩) fun x k ↦ by
    simp only [example_58_f_apply, example_58_g_apply, inner_ofReal_smul_prod,
      mul_inv_cancel₀ (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)]

/-- `example58F e` is not a b-Riesz basis relative to `e` (`(e, example58F e)` has no upper
biframe bound). -/
theorem example_58_not_isBiframe_ef (e : HilbertBasis ℕ 𝕜 H) :
    ¬ IsBiframe 𝕜 e (example58F e) := by
  rw [isBiframe_iff]; rintro ⟨A, B, hAB⟩
  obtain ⟨_, _, hquad⟩ := isBiframeWithBounds_iff.mp hAB
  obtain ⟨m, hm⟩ := exists_nat_gt B
  obtain ⟨S, hsum, _, hhi⟩ := hquad (e m)
  have hs := hasSum_single m (f := fun k : ℕ ↦ ⟪e k, e m⟫_𝕜 * ⟪e m, example58F e k⟫_𝕜)
    (fun k hk ↦ by simp [hb_inner_ne e hk])
  rw [example_58_f_apply, inner_ofReal_smul_right, hb_inner_self, one_mul, mul_one] at hs
  have hS_eq : S = ((m + 1 : ℕ) : ℝ) := RCLike.ofReal_injective (hsum.unique hs)
  rw [hb_norm_sq, mul_one, hS_eq] at hhi; push_cast at hhi; linarith

/-- `example58G e` is not a b-Riesz basis relative to `e` (`(e, example58G e)` has no lower
biframe bound). -/
theorem example_58_not_isBiframe_eg (e : HilbertBasis ℕ 𝕜 H) :
    ¬ IsBiframe 𝕜 e (example58G e) := by
  rw [isBiframe_iff]; rintro ⟨A, B, hAB⟩
  obtain ⟨hA, _, hquad⟩ := isBiframeWithBounds_iff.mp hAB
  obtain ⟨m, hm⟩ := exists_nat_gt A⁻¹
  obtain ⟨S, hsum, hlo, _⟩ := hquad (e m)
  have hs := hasSum_single m (f := fun k : ℕ ↦ ⟪e k, e m⟫_𝕜 * ⟪e m, example58G e k⟫_𝕜)
    (fun k hk ↦ by simp [hb_inner_ne e hk])
  rw [example_58_g_apply, inner_ofReal_smul_right, hb_inner_self, one_mul, mul_one] at hs
  have hS_eq : S = ((m + 1 : ℕ) : ℝ)⁻¹ := RCLike.ofReal_injective (hsum.unique hs)
  rw [hb_norm_sq, mul_one, hS_eq] at hlo
  have hlt : ((m + 1 : ℕ) : ℝ)⁻¹ < A := by
    rw [inv_lt_comm₀ (by positivity) hA]; push_cast; linarith
  linarith

end Example58

/-- Standard orthonormal basis `{(1, 0), (0, 1)}` of `ℝ²` in Example 6.13. -/
noncomputable def example72E : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- Definitional equation for `example72E`. -/
theorem example_72_e_def :
    example72E = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] := by
  unfold example72E; rfl

/-- The b-Riesz basis `{(3, -1), (-1, 2)}` of `ℝ²` in Example 6.13. -/
noncomputable def example72F : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![3, -1], WithLp.toLp 2 ![-1, 2]]

/-- Definitional equation for `example72F`. -/
theorem example_72_f_def :
    example72F = ![WithLp.toLp 2 ![3, -1], WithLp.toLp 2 ![-1, 2]] := by
  unfold example72F; rfl

/-- The non-b-Riesz basis `{(0, 1 / 5), (-1, 13 / 5)}` of `ℝ²` in Example 6.13. -/
noncomputable def example72G : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 1 / 5], WithLp.toLp 2 ![-1, 13 / 5]]

/-- Definitional equation for `example72G`. -/
theorem example_72_g_def :
    example72G = ![WithLp.toLp 2 ![0, 1 / 5], WithLp.toLp 2 ![-1, 13 / 5]] := by
  unfold example72G; rfl

/-- `(example72E, example72F)` is a biframe on `ℝ²` (`example72F ∈ [example72E]`). -/
theorem example_72_isBiframe_ef : IsBiframe ℝ example72E example72F :=
  example_71_ii_isBiframeWithBounds.isBiframe

/-- `(example72E, example72G)` is not a biframe on `ℝ²` (vanishes at `(13 / 4, 1)`). -/
theorem example_72_not_isBiframe_eg : ¬ IsBiframe ℝ example72E example72G := by
  refine fin2_not_isBiframe_of_root (vec2 (13 / 4) 1) (by simp) ?_
  rw [example_72_e_def, example_72_g_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_vec2, vec2_zero, vec2_one]; norm_num

/-- `(example72F, example72G)` is a `(1 / 6, 7)`-biframe on `ℝ²` (Example 6.13). -/
theorem example_72_isBiframeWithBounds_fg :
    IsBiframeWithBounds ℝ example72F example72G (1 / 6) 7 := by
  refine fin2_biframe_of_quad_bounds (by norm_num) (by norm_num) fun x ↦ ?_
  have hpoly : ⟪example72F 0, x⟫_ℝ * ⟪x, example72G 0⟫_ℝ +
      ⟪example72F 1, x⟫_ℝ * ⟪x, example72G 1⟫_ℝ =
      x 0 ^ 2 + 5 * x 1 ^ 2 - 4 * x 0 * x 1 := by
    rw [example_72_f_def, example_72_g_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_vec2]; ring
  rw [hpoly]
  exact ⟨by nlinarith [sq_nonneg (x 0 - (12 / 5 : ℝ) * x 1), sq_nonneg (x 1)],
    by nlinarith [sq_nonneg (x 0 + (1 / 3 : ℝ) * x 1), sq_nonneg (x 1)]⟩

end Section6Examples

end Papers.arxiv_2405_16990
