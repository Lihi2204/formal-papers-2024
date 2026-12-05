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

- Section 3 (`main.tex:157-250`, Examples `\ref{35}`(i)–(v) and `\ref{37}`):
  `example_35_i_f`, `example_35_i_g`, `example_35_i_not_isBesselFamily_f`,
  `example_35_i_not_isBesselFamily_g`, `example_35_i_isBiframeWithBounds`,
  `example_35_ii_f`, `example_35_ii_g`, `example_35_ii_isBesselFamily_f`,
  `example_35_ii_isBesselFamily_g`, `example_35_ii_not_isBiframe`,
  `example_35_iii_f`, `example_35_iii_g`, `example_35_iii_isHilbertFrame_f`,
  `example_35_iii_isHilbertFrame_g`, `example_35_iii_not_isBiframe`,
  `example_35_iv_f`, `example_35_iv_g`, `example_35_iv_isRieszBasis_f`,
  `example_35_iv_isRieszBasis_g`, `example_35_iv_not_isBiframe`,
  `example_35_v_not_isBiframe`, `example_37_f`, `example_37_g_corrected`,
  `example_37_isPairFrame`, `example_37_not_isBiframe`.
- Section 4 (`main.tex:355-393`, Example `\ref{42}`):
  `example_42_op`, `example_42_op_inner_self_nonneg`, `example_42_op_inner_self_pos`,
  `example_42_op_not_isSelfAdjoint`, `example_42_op_not_isPositive`.
- Section 5 (`main.tex:418-441`, Example `\ref{41}`(i)–(ii)):
  `example_41_i_f`, `example_41_i_g`, `example_41_i_isHilbertFrame_f`,
  `example_41_i_not_isBesselFamily_g`, `example_41_i_isBiframeWithBounds`,
  `example_41_i_g_parseval`, `example_41_i_isParsevalBiframe`,
  `example_41_ii_f`, `example_41_ii_g`, `example_41_ii_isBesselFamily_f`,
  `example_41_ii_not_isBesselFamily_g`, `example_41_ii_isParsevalBiframe`.
- Section 6 (`main.tex:680-811`, Examples `\ref{71}`(ii), `\ref{54}`, `(Q_4)`, `\ref{58}`,
  and `\ref{72}`):
  `example_71_ii_e`, `example_71_ii_f`, `example_71_ii_isBiframeWithBounds`,
  `example_71_ii_not_orthonormal_f`, `example_54_e`, `example_54_delta`, `example_54_f`,
  `example_54_isPairFrame_e`, `example_54_isPairFrame_delta`,
  `example_q4_e`, `example_q4_f`, `example_q4_g`,
  `example_q4_isBiframeWithBounds_ef`, `example_q4_isBiframeWithBounds_eg`,
  `example_q4_not_isBiframe_fg`, `example_58_f`, `example_58_g`,
  `example_58_isParsevalBiframe`, `example_58_not_isBiframe_ef`,
  `example_58_not_isBiframe_eg`, `example_72_e`, `example_72_f`, `example_72_g`,
  `example_72_isBiframe_ef`, `example_72_not_isBiframe_eg`,
  `example_72_isBiframeWithBounds_fg`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2405_16990/Counterexamples.lean` for
discrepancies in the printed text of Examples `\ref{37}` and `\ref{41}`(i) together with the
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

/-! ### Example `\ref{35}`(i)–(v): Separation of biframe, Bessel, frame, and Riesz properties -/

section Example35

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- First sequence `{e₀, 2e₁, (1/3)e₂, 4e₃, ...}` in Example `\ref{35}`(i). -/
noncomputable def example_35_i_f (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  if Even k then RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k
  else RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k

/-- Definitional equation for `example_35_i_f`. -/
theorem example_35_i_f_def (e : HilbertBasis ℕ 𝕜 H) :
    example_35_i_f e = fun k ↦
      if Even k then RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k
      else RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k := by unfold example_35_i_f; rfl

/-- Pointwise evaluation of `example_35_i_f`. -/
@[simp] theorem example_35_i_f_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example_35_i_f e k =
      if Even k then RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k
      else RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k := by unfold example_35_i_f; rfl

/-- Second sequence `{2e₀, e₁, 4e₂, (1/3)e₃, ...}` in Example `\ref{35}`(i). -/
noncomputable def example_35_i_g (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  if Even k then RCLike.ofReal (K := 𝕜) ((k + 2 : ℕ) : ℝ) • e k
  else RCLike.ofReal (K := 𝕜) ((k : ℝ)⁻¹) • e k

/-- Definitional equation for `example_35_i_g`. -/
theorem example_35_i_g_def (e : HilbertBasis ℕ 𝕜 H) :
    example_35_i_g e = fun k ↦
      if Even k then RCLike.ofReal (K := 𝕜) ((k + 2 : ℕ) : ℝ) • e k
      else RCLike.ofReal (K := 𝕜) ((k : ℝ)⁻¹) • e k := by unfold example_35_i_g; rfl

/-- Pointwise evaluation of `example_35_i_g`. -/
@[simp] theorem example_35_i_g_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example_35_i_g e k =
      if Even k then RCLike.ofReal (K := 𝕜) ((k + 2 : ℕ) : ℝ) • e k
      else RCLike.ofReal (K := 𝕜) ((k : ℝ)⁻¹) • e k := by unfold example_35_i_g; rfl

/-- `example_35_i_f e` is not a Bessel family for any bound `B`. -/
theorem example_35_i_not_isBesselFamily_f (e : HilbertBasis ℕ 𝕜 H) (B : ℝ) :
    ¬ IsBesselFamily 𝕜 (example_35_i_f e) B := by
  rw [isBesselFamily_iff]; rintro ⟨_, hB⟩
  obtain ⟨m, hm⟩ := exists_nat_gt B
  let n := 2 * m + 1
  obtain ⟨hsum, hle⟩ := hB (e n)
  have hodd : ¬ Even n := by simp [n]
  have hle_n := hsum.le_tsum n (fun _ _ ↦ sq_nonneg _)
  have hfn : example_35_i_f e n = RCLike.ofReal (K := 𝕜) ((n + 1 : ℕ) : ℝ) • e n := by
    rw [example_35_i_f_apply, ite_eq_right_iff.mpr fun h ↦ (hodd h).elim]
  rw [hfn, norm_ofReal_smul_inner_sq, hb_inner_self, norm_one, one_pow, mul_one] at hle_n
  rw [hb_norm_sq, mul_one] at hle
  have hm' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hnB : B < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  nlinarith

/-- `example_35_i_g e` is not a Bessel family for any bound `B`. -/
theorem example_35_i_not_isBesselFamily_g (e : HilbertBasis ℕ 𝕜 H) (B : ℝ) :
    ¬ IsBesselFamily 𝕜 (example_35_i_g e) B := by
  rw [isBesselFamily_iff]; rintro ⟨_, hB⟩
  obtain ⟨m, hm⟩ := exists_nat_gt B
  let n := 2 * m
  obtain ⟨hsum, hle⟩ := hB (e n)
  have hle_n := hsum.le_tsum n (fun _ _ ↦ sq_nonneg _)
  have hgn : example_35_i_g e n = RCLike.ofReal (K := 𝕜) ((n + 2 : ℕ) : ℝ) • e n := by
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

/-- `(example_35_i_f e, example_35_i_g e)` is a `(1, 2)`-biframe on `H` (Example `\ref{35}`(i)). -/
theorem example_35_i_isBiframeWithBounds (e : HilbertBasis ℕ 𝕜 H) :
    IsBiframeWithBounds 𝕜 (example_35_i_f e) (example_35_i_g e) 1 2 :=
  diag_biframe_of_bounds e zero_lt_one (by norm_num) ex35_i_coeff_bounds fun x k ↦ by
    by_cases hk : Even k <;>
      simp only [example_35_i_f_apply, example_35_i_g_apply, ex35_i_coeff, hk, ↓reduceIte,
        inner_ofReal_smul_prod]

/-- First Bessel sequence `{e₀, (1/2)e₁, (1/3)e₂, ...}` in Example `\ref{35}`(ii). -/
noncomputable def example_35_ii_f (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k

/-- Definitional equation for `example_35_ii_f`. -/
theorem example_35_ii_f_def (e : HilbertBasis ℕ 𝕜 H) :
    example_35_ii_f e = fun k ↦ RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k := by
  unfold example_35_ii_f; rfl

/-- Pointwise evaluation of `example_35_ii_f`. -/
@[simp] theorem example_35_ii_f_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example_35_ii_f e k = RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k := by
  unfold example_35_ii_f; rfl

/-- Second Bessel sequence `{0, e₀, 0, (1/2)e₁, ...}` in Example `\ref{35}`(ii). -/
noncomputable def example_35_ii_g (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  if Even k then 0 else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)

/-- Definitional equation for `example_35_ii_g`. -/
theorem example_35_ii_g_def (e : HilbertBasis ℕ 𝕜 H) :
    example_35_ii_g e = fun k ↦
      if Even k then 0 else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2) := by
  unfold example_35_ii_g; rfl

/-- Pointwise evaluation of `example_35_ii_g`. -/
@[simp] theorem example_35_ii_g_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example_35_ii_g e k =
      if Even k then 0 else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2) := by
  unfold example_35_ii_g; rfl

/-- `example_35_ii_f e` is a Bessel family with bound `1`. -/
theorem example_35_ii_isBesselFamily_f (e : HilbertBasis ℕ 𝕜 H) :
    IsBesselFamily 𝕜 (example_35_ii_f e) 1 := by
  rw [isBesselFamily_iff]; refine ⟨zero_le_one, fun x ↦ ?_⟩
  have hle_term : ∀ k : ℕ, ‖⟪example_35_ii_f e k, x⟫_𝕜‖ ^ 2 ≤ ‖⟪e k, x⟫_𝕜‖ ^ 2 := fun k ↦ by
    rw [example_35_ii_f_apply, norm_ofReal_smul_inner_sq]
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have hinv1 := inv_le_one_of_one_le₀ h1
    have hinv0 := inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
    have hsq1 : (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤ 1 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)).trans_eq (one_mul _)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_term (hb_summable_norm_sq e x)
  exact ⟨hsum, (hsum.tsum_le_tsum hle_term (hb_summable_norm_sq e x)).trans_eq
    (by rw [hb_tsum_norm_sq, one_mul])⟩

/-- `example_35_ii_g e` is a Bessel family with bound `1`. -/
theorem example_35_ii_isBesselFamily_g (e : HilbertBasis ℕ 𝕜 H) :
    IsBesselFamily 𝕜 (example_35_ii_g e) 1 := by
  rw [isBesselFamily_iff]; refine ⟨zero_le_one, fun x ↦ ?_⟩
  let φ : ℕ → ℝ := fun k ↦ ‖⟪example_35_ii_g e k, x⟫_𝕜‖ ^ 2
  have heven_eq : (fun m : ℕ ↦ φ (2 * m)) = fun _ ↦ 0 := by
    funext m; dsimp only [φ]
    rw [example_35_ii_g_apply, ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul m)).elim]; simp
  have hodd_eq : (fun m : ℕ ↦ φ (2 * m + 1)) = fun m ↦ ‖⟪example_35_ii_f e m, x⟫_𝕜‖ ^ 2 := by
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

/-- `(example_35_ii_f e, example_35_ii_g e)` is not a biframe (Example `\ref{35}`(ii)). -/
theorem example_35_ii_not_isBiframe (e : HilbertBasis ℕ 𝕜 H) :
    ¬ IsBiframe 𝕜 (example_35_ii_f e) (example_35_ii_g e) := by
  rw [isBiframe_iff]; rintro ⟨A, B, hAB⟩
  obtain ⟨hA, _, hquad⟩ := isBiframeWithBounds_iff.mp hAB
  obtain ⟨S, hsum, hlo, _⟩ := hquad (e 0)
  have hzero_term : (fun k : ℕ ↦ ⟪example_35_ii_f e k, e 0⟫_𝕜 * ⟪e 0, example_35_ii_g e k⟫_𝕜) =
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

/-- First frame sequence `{-(1/2)e₀, (1/2)e₀, e₁, e₂, ...}` in Example `\ref{35}`(iii). -/
noncomputable def example_35_iii_f (e : HilbertBasis ℕ 𝕜 H) : ℕ → H
  | 0 => RCLike.ofReal (K := 𝕜) (-(1 / 2 : ℝ)) • e 0
  | 1 => RCLike.ofReal (K := 𝕜) (1 / 2 : ℝ) • e 0
  | k + 2 => e (k + 1)

/-- Definitional equation for `example_35_iii_f`. -/
theorem example_35_iii_f_def (e : HilbertBasis ℕ 𝕜 H) :
    example_35_iii_f e = fun k ↦ match k with
      | 0 => RCLike.ofReal (K := 𝕜) (-(1 / 2 : ℝ)) • e 0
      | 1 => RCLike.ofReal (K := 𝕜) (1 / 2 : ℝ) • e 0
      | k + 2 => e (k + 1) := by
  unfold example_35_iii_f; funext k; cases k with | zero => rfl | succ k => cases k <;> rfl

@[simp] private lemma example_35_iii_f_zero (e : HilbertBasis ℕ 𝕜 H) :
    example_35_iii_f e 0 = RCLike.ofReal (K := 𝕜) (-(1 / 2 : ℝ)) • e 0 := by
  unfold example_35_iii_f; rfl
@[simp] private lemma example_35_iii_f_one (e : HilbertBasis ℕ 𝕜 H) :
    example_35_iii_f e 1 = RCLike.ofReal (K := 𝕜) (1 / 2 : ℝ) • e 0 := by
  unfold example_35_iii_f; rfl
@[simp] private lemma example_35_iii_f_add_two (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example_35_iii_f e (k + 2) = e (k + 1) := by unfold example_35_iii_f; rfl

/-- Second frame sequence `{e₀, e₀, e₁, e₂, ...}` in Example `\ref{35}`(iii). -/
noncomputable def example_35_iii_g (e : HilbertBasis ℕ 𝕜 H) : ℕ → H
  | 0 => e 0
  | 1 => e 0
  | k + 2 => e (k + 1)

/-- Definitional equation for `example_35_iii_g`. -/
theorem example_35_iii_g_def (e : HilbertBasis ℕ 𝕜 H) :
    example_35_iii_g e = fun k ↦ match k with
      | 0 => e 0
      | 1 => e 0
      | k + 2 => e (k + 1) := by
  unfold example_35_iii_g; funext k; cases k with | zero => rfl | succ k => cases k <;> rfl

@[simp] private lemma example_35_iii_g_zero (e : HilbertBasis ℕ 𝕜 H) :
    example_35_iii_g e 0 = e 0 := by unfold example_35_iii_g; rfl
@[simp] private lemma example_35_iii_g_one (e : HilbertBasis ℕ 𝕜 H) :
    example_35_iii_g e 1 = e 0 := by unfold example_35_iii_g; rfl
@[simp] private lemma example_35_iii_g_add_two (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example_35_iii_g e (k + 2) = e (k + 1) := by unfold example_35_iii_g; rfl

private lemma hb_tail_hasSum_norm_sq (e : HilbertBasis ℕ 𝕜 H) (x : H) :
    HasSum (fun k : ℕ ↦ ‖⟪e (k + 1), x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2 - ‖⟪e 0, x⟫_𝕜‖ ^ 2) := by
  simpa only [Finset.sum_range_one] using
    (hasSum_nat_add_iff' (f := fun k : ℕ ↦ ‖⟪e k, x⟫_𝕜‖ ^ 2) 1).mpr (hb_hasSum_norm_sq e x)

/-- `example_35_iii_f e` is a Hilbert frame with bounds `1 / 2` and `1`. -/
theorem example_35_iii_isHilbertFrame_f (e : HilbertBasis ℕ 𝕜 H) :
    IsHilbertFrame 𝕜 (example_35_iii_f e) (1 / 2) 1 := by
  rw [isHilbertFrame_iff]; refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  have hshift : HasSum (fun k : ℕ ↦ ‖⟪example_35_iii_f e (k + 2), x⟫_𝕜‖ ^ 2)
      (‖x‖ ^ 2 - ‖⟪e 0, x⟫_𝕜‖ ^ 2) := by
    simpa only [example_35_iii_f_add_two] using hb_tail_hasSum_norm_sq e x
  have hfull := (hasSum_nat_add_iff (f := fun k : ℕ ↦ ‖⟪example_35_iii_f e k, x⟫_𝕜‖ ^ 2) 2).mp
    hshift
  have hhead : (∑ i ∈ Finset.range 2, ‖⟪example_35_iii_f e i, x⟫_𝕜‖ ^ 2) =
      (1 / 2 : ℝ) * ‖⟪e 0, x⟫_𝕜‖ ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [example_35_iii_f_zero, example_35_iii_f_one, norm_ofReal_smul_inner_sq]; ring
  rw [hhead] at hfull
  have he0_le : ‖⟪e 0, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    ((hb_summable_norm_sq e x).le_tsum 0 (fun _ _ ↦ sq_nonneg _)).trans_eq (hb_tsum_norm_sq e x)
  refine ⟨hfull.summable, ?_, ?_⟩ <;> rw [hfull.tsum_eq] <;> linarith [sq_nonneg ‖⟪e 0, x⟫_𝕜‖]

/-- `example_35_iii_g e` is a Hilbert frame with bounds `1` and `2`. -/
theorem example_35_iii_isHilbertFrame_g (e : HilbertBasis ℕ 𝕜 H) :
    IsHilbertFrame 𝕜 (example_35_iii_g e) 1 2 := by
  rw [isHilbertFrame_iff]; refine ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
  have hshift : HasSum (fun k : ℕ ↦ ‖⟪example_35_iii_g e (k + 2), x⟫_𝕜‖ ^ 2)
      (‖x‖ ^ 2 - ‖⟪e 0, x⟫_𝕜‖ ^ 2) := by
    simpa only [example_35_iii_g_add_two] using hb_tail_hasSum_norm_sq e x
  have hfull := (hasSum_nat_add_iff (f := fun k : ℕ ↦ ‖⟪example_35_iii_g e k, x⟫_𝕜‖ ^ 2) 2).mp
    hshift
  have hhead : (∑ i ∈ Finset.range 2, ‖⟪example_35_iii_g e i, x⟫_𝕜‖ ^ 2) =
      2 * ‖⟪e 0, x⟫_𝕜‖ ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [example_35_iii_g_zero, example_35_iii_g_one]; ring
  rw [hhead] at hfull
  have he0_le : ‖⟪e 0, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    ((hb_summable_norm_sq e x).le_tsum 0 (fun _ _ ↦ sq_nonneg _)).trans_eq (hb_tsum_norm_sq e x)
  refine ⟨hfull.summable, ?_, ?_⟩ <;> rw [hfull.tsum_eq] <;> linarith [sq_nonneg ‖⟪e 0, x⟫_𝕜‖]

/-- `(example_35_iii_f e, example_35_iii_g e)` is not a biframe (Example `\ref{35}`(iii)). -/
theorem example_35_iii_not_isBiframe (e : HilbertBasis ℕ 𝕜 H) :
    ¬ IsBiframe 𝕜 (example_35_iii_f e) (example_35_iii_g e) := by
  rw [isBiframe_iff]; rintro ⟨A, B, hAB⟩
  obtain ⟨hA, _, hquad⟩ := isBiframeWithBounds_iff.mp hAB
  obtain ⟨S, hsum, hlo, _⟩ := hquad (e 0)
  let φ : ℕ → 𝕜 := fun k ↦ ⟪example_35_iii_f e k, e 0⟫_𝕜 * ⟪e 0, example_35_iii_g e k⟫_𝕜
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
`\ref{35}`(iv). -/
noncomputable def example_35_iv_f (k : ℤ) :
    MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  fourierBasis (T := (1 : ℝ)) k

/-- Definitional equation for `example_35_iv_f`. -/
theorem example_35_iv_f_def :
    example_35_iv_f = fun k : ℤ ↦ fourierBasis (T := (1 : ℝ)) k := by unfold example_35_iv_f; rfl

/-- Pointwise evaluation of `example_35_iv_f`. -/
@[simp] theorem example_35_iv_f_apply (k : ℤ) :
    example_35_iv_f k = fourierBasis (T := (1 : ℝ)) k := by unfold example_35_iv_f; rfl

/-- Modulated Fourier Riesz basis `{E_1 e_k}_{k ∈ ℤ}` on `L²(AddCircle 1)` in Example
`\ref{35}`(iv). -/
noncomputable def example_35_iv_g (k : ℤ) :
    MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  fourierLp (T := (1 : ℝ)) ∞ 1 • fourierBasis (T := (1 : ℝ)) k

/-- Definitional equation for `example_35_iv_g`. -/
theorem example_35_iv_g_def :
    example_35_iv_g = fun k : ℤ ↦
      fourierLp (T := (1 : ℝ)) ∞ 1 • fourierBasis (T := (1 : ℝ)) k := by
  unfold example_35_iv_g; rfl

/-- Pointwise evaluation of `example_35_iv_g`. -/
@[simp] theorem example_35_iv_g_apply (k : ℤ) :
    example_35_iv_g k = fourierLp (T := (1 : ℝ)) ∞ 1 • fourierBasis (T := (1 : ℝ)) k := by
  unfold example_35_iv_g; rfl

/-- `example_35_iv_f` is a Riesz basis with bounds `1` and `1`. -/
theorem example_35_iv_isRieszBasis_f : IsRieszBasis ℂ example_35_iv_f 1 1 :=
  (fourierBasis (T := (1 : ℝ))).isRieszBasis

/-- `example_35_iv_g` is a Riesz basis with bounds `1` and `1`. -/
theorem example_35_iv_isRieszBasis_g : IsRieszBasis ℂ example_35_iv_g 1 1 := by
  have heq : example_35_iv_g = (fourierBasis (T := (1 : ℝ))) ∘ Equiv.addLeft (1 : ℤ) := by
    funext k; rw [example_35_iv_g_apply]
    exact TauCeti.fourierLp_smul_fourierBasis (T := (1 : ℝ)) 1 k
  rw [heq]
  exact (isRieszBasis_comp_equiv_iff (Equiv.addLeft (1 : ℤ))).mpr
    (fourierBasis (T := (1 : ℝ))).isRieszBasis

/-- `(example_35_iv_f, example_35_iv_g)` is not a biframe (Example `\ref{35}`(iv)). -/
theorem example_35_iv_not_isBiframe : ¬ IsBiframe ℂ example_35_iv_f example_35_iv_g := by
  rw [isBiframe_iff]; rintro ⟨A, B, hAB⟩
  obtain ⟨hA, _, hquad⟩ := isBiframeWithBounds_iff.mp hAB
  let b := fourierBasis (T := (1 : ℝ))
  obtain ⟨S, hsum, hlo, _⟩ := hquad (b 1)
  have hzero_term :
      (fun k : ℤ ↦ ⟪example_35_iv_f k, b 1⟫_ℂ * ⟪b 1, example_35_iv_g k⟫_ℂ) = fun _ ↦ 0 := by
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
do not form a biframe (Example `\ref{35}`(v)). -/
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

/-! ### Example `\ref{37}` (corrected): A pair frame on `ℝ²` that is not a biframe -/

section Example37

/-- First family `{(1, 2), (8 / 7, 4)}` on `ℝ²` in Example `\ref{37}`. -/
noncomputable def example_37_f : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 2], WithLp.toLp 2 ![8 / 7, 4]]

/-- Definitional equation for `example_37_f`. -/
theorem example_37_f_def :
    example_37_f = ![WithLp.toLp 2 ![1, 2], WithLp.toLp 2 ![8 / 7, 4]] := by
  unfold example_37_f; rfl

/-- Corrected second family `{(-1, 175 / 21), (7 / 4, -14 / 3)}` on `ℝ²` in Example `\ref{37}`. -/
noncomputable def example_37_g_corrected : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-1, 175 / 21], WithLp.toLp 2 ![7 / 4, -14 / 3]]

/-- Definitional equation for `example_37_g_corrected`. -/
theorem example_37_g_corrected_def :
    example_37_g_corrected =
      ![WithLp.toLp 2 ![-1, 175 / 21], WithLp.toLp 2 ![7 / 4, -14 / 3]] := by
  unfold example_37_g_corrected; rfl

/-- `(example_37_f, example_37_g_corrected)` is a pair frame on `ℝ²` (Example `\ref{37}`). -/
theorem example_37_isPairFrame : IsPairFrame ℝ example_37_f example_37_g_corrected := by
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

/-- `(example_37_f, example_37_g_corrected)` is not a biframe on `ℝ²` (Example `\ref{37}`). -/
theorem example_37_not_isBiframe : ¬ IsBiframe ℝ example_37_f example_37_g_corrected := by
  refine fin2_not_isBiframe_of_root (vec2 (-4 + 3 * Real.sqrt 2) 1) (by simp) ?_
  have hpoly : ⟪example_37_f 0, vec2 (-4 + 3 * Real.sqrt 2) 1⟫_ℝ *
      ⟪vec2 (-4 + 3 * Real.sqrt 2) 1, example_37_g_corrected 0⟫_ℝ +
      ⟪example_37_f 1, vec2 (-4 + 3 * Real.sqrt 2) 1⟫_ℝ *
      ⟪vec2 (-4 + 3 * Real.sqrt 2) 1, example_37_g_corrected 1⟫_ℝ =
      (-4 + 3 * Real.sqrt 2) ^ 2 - 2 * 1 ^ 2 + 8 * (-4 + 3 * Real.sqrt 2) * 1 := by
    rw [example_37_f_def, example_37_g_corrected_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_vec2, vec2_zero, vec2_one]; ring
  rw [hpoly]; linear_combination 9 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

end Example37

/-! ### Example `\ref{42}`: Non-self-adjoint positive-form matrix operator on `ℝ²` -/

section Example42

/-- The real `2 × 2` matrix operator `[[1, 3], [2, 8]]` on `ℝ²` from Example `\ref{42}`. -/
noncomputable def example_42_op : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin !![(1 : ℝ), 3; 2, 8]).toContinuousLinearMap

/-- Definitional equation for `example_42_op`. -/
theorem example_42_op_def :
    example_42_op = (Matrix.toEuclideanLin !![(1 : ℝ), 3; 2, 8]).toContinuousLinearMap := by
  unfold example_42_op; rfl

/-- Pointwise evaluation of `example_42_op`. -/
@[simp] theorem example_42_op_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example_42_op x = WithLp.toLp 2 ![x 0 + 3 * x 1, 2 * x 0 + 8 * x 1] := by
  rw [example_42_op_def, vec2_ext_iff]
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The quadratic form `⟪example_42_op x, x⟫_ℝ` is nonnegative for every `x : ℝ²`. -/
theorem example_42_op_inner_self_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ⟪example_42_op x, x⟫_ℝ := by
  rw [example_42_op_apply, inner_vec2]
  have hid : (x 0 + 3 * x 1) * x 0 + (2 * x 0 + 8 * x 1) * x 1 =
      (x 0 + (5 / 2 : ℝ) * x 1) ^ 2 + (7 / 4 : ℝ) * x 1 ^ 2 := by ring
  change 0 ≤ (x 0 + 3 * x 1) * x 0 + (2 * x 0 + 8 * x 1) * x 1; rw [hid]; positivity

/-- The quadratic form `⟪example_42_op x, x⟫_ℝ` is strictly positive for every `x ≠ 0`. -/
theorem example_42_op_inner_self_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < ⟪example_42_op x, x⟫_ℝ := by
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

/-- `example_42_op` is not self-adjoint on `ℝ²` (Example `\ref{42}`). -/
theorem example_42_op_not_isSelfAdjoint : ¬ IsSelfAdjoint example_42_op := by
  intro hsa
  have hadj := ContinuousLinearMap.adjoint_inner_left example_42_op (vec2 1 0) (vec2 0 1)
  rw [hsa.adjoint_eq] at hadj
  simp only [example_42_op_apply, inner_vec2, vec2_zero, vec2_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hadj
  norm_num at hadj

/-- Because Mathlib's `ContinuousLinearMap.IsPositive` requires symmetry (`IsSelfAdjoint`),
`example_42_op` does not satisfy `ContinuousLinearMap.IsPositive`. -/
theorem example_42_op_not_isPositive : ¬ example_42_op.IsPositive :=
  fun hpos ↦ example_42_op_not_isSelfAdjoint hpos.isSelfAdjoint

end Example42

/-! ### Example `\ref{41}`(i)–(ii): Frame/non-frame and Bessel/non-Bessel biframe pairs -/

section Example41

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Unconditional frame sequence `{e₀, e₀, e₁, (1/2)e₁, e₂, (1/3)e₂, ...}` repairing
Example `\ref{41}`(i). -/
noncomputable def example_41_i_f (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  if Even k then e (k / 2)
  else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)

/-- Definitional equation for `example_41_i_f`. -/
theorem example_41_i_f_def (e : HilbertBasis ℕ 𝕜 H) :
    example_41_i_f e = fun k ↦
      if Even k then e (k / 2)
      else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2) := by
  unfold example_41_i_f; rfl

/-- Pointwise evaluation of `example_41_i_f`. -/
@[simp] theorem example_41_i_f_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example_41_i_f e k =
      if Even k then e (k / 2)
      else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2) := by
  unfold example_41_i_f; rfl

/-- Compensating non-frame sequence `{e₀, 0, (1/2)e₁, (3/2)e₁, ...}` repairing
Example `\ref{41}`(i). -/
noncomputable def example_41_i_g (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  if Even k then RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)
  else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ) - ((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)

/-- Definitional equation for `example_41_i_g`. -/
theorem example_41_i_g_def (e : HilbertBasis ℕ 𝕜 H) :
    example_41_i_g e = fun k ↦
      if Even k then RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)
      else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ) - ((k / 2 + 1 : ℕ) : ℝ)⁻¹) •
        e (k / 2) := by unfold example_41_i_g; rfl

/-- Pointwise evaluation of `example_41_i_g`. -/
@[simp] theorem example_41_i_g_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example_41_i_g e k =
      if Even k then RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)
      else RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ) - ((k / 2 + 1 : ℕ) : ℝ)⁻¹) •
        e (k / 2) := by unfold example_41_i_g; rfl

/-- `example_41_i_f e` is a Hilbert frame with bounds `1` and `2`. -/
theorem example_41_i_isHilbertFrame_f (e : HilbertBasis ℕ 𝕜 H) :
    IsHilbertFrame 𝕜 (example_41_i_f e) 1 2 := by
  rw [isHilbertFrame_iff]; refine ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
  let φ : ℕ → ℝ := fun k ↦ ‖⟪example_41_i_f e k, x⟫_𝕜‖ ^ 2
  have heven_eq : (fun m : ℕ ↦ φ (2 * m)) = fun m ↦ ‖⟪e m, x⟫_𝕜‖ ^ 2 := by
    funext m; dsimp only [φ]
    have hdiv : (2 * m) / 2 = m := by omega
    rw [example_41_i_f_apply, ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul m)).elim, hdiv]
  obtain ⟨hf_sum, hf_le⟩ := (isBesselFamily_iff.mp (example_35_ii_isBesselFamily_f e)).2 x
  have hodd_eq : (fun m : ℕ ↦ φ (2 * m + 1)) = fun m ↦ ‖⟪example_35_ii_f e m, x⟫_𝕜‖ ^ 2 := by
    funext m; dsimp only [φ]
    have hodd : ¬ Even (2 * m + 1) := by simp
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [example_41_i_f_apply, ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, hdiv,
      example_35_ii_f_apply]
  have hall := HasSum.even_add_odd (f := φ) (by rw [heven_eq]; exact hb_hasSum_norm_sq e x)
    (by rw [hodd_eq]; exact hf_sum.hasSum)
  have hnn : 0 ≤ ∑' m, ‖⟪example_35_ii_f e m, x⟫_𝕜‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  refine ⟨hall.summable, ?_, ?_⟩ <;> rw [hall.tsum_eq] <;> linarith

/-- `example_41_i_g e` is not a Bessel family (hence not a frame). -/
theorem example_41_i_not_isBesselFamily_g (e : HilbertBasis ℕ 𝕜 H) (B : ℝ) :
    ¬ IsBesselFamily 𝕜 (example_41_i_g e) B := by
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
  have hgn : example_41_i_g e n =
      RCLike.ofReal (K := 𝕜) (((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)⁻¹) • e m := by
    rw [example_41_i_g_apply, ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, hdiv]
  rw [hgn, norm_ofReal_smul_inner_sq, hb_inner_self, norm_one, one_pow, mul_one] at hle_n
  rw [hb_norm_sq, mul_one] at hle; nlinarith

/-- `(example_41_i_f e, example_41_i_g e)` is a `(1, 2)`-biframe on `H` (Example `\ref{41}`(i)
repaired). -/
theorem example_41_i_isBiframeWithBounds (e : HilbertBasis ℕ 𝕜 H) :
    IsBiframeWithBounds 𝕜 (example_41_i_f e) (example_41_i_g e) 1 2 := by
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
    have hf2 : example_41_i_f e (2 * m) = RCLike.ofReal (K := 𝕜) 1 • e m := by
      rw [example_41_i_f_apply, ite_eq_left_iff.mpr fun h ↦ (h hev).elim, hdiv, RCLike.ofReal_one,
        one_smul]
    have hg2 : example_41_i_g e (2 * m) = RCLike.ofReal (K := 𝕜) (a m) • e m := by
      rw [example_41_i_g_apply, ite_eq_left_iff.mpr fun h ↦ (h hev).elim, hdiv]
    rw [hf2, hg2, inner_ofReal_smul_prod, one_mul]
  · have hodd : ¬ Even (2 * m + 1) := by simp
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [example_41_i_f_apply, example_41_i_g_apply,
      ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, ite_eq_right_iff.mpr fun h ↦ (hodd h).elim,
      hdiv, inner_ofReal_smul_prod]

/-- Parseval-normalized companion sequence `{e₀, 0, (1/2)e₁, e₁, (1/3)e₂, 2e₂, ...}` forming a
Parseval biframe with `example_41_i_f e`. -/
noncomputable def example_41_i_g_parseval (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  if Even k then RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)
  else RCLike.ofReal (K := 𝕜) ((k / 2 : ℕ) : ℝ) • e (k / 2)

/-- Definitional equation for `example_41_i_g_parseval`. -/
theorem example_41_i_g_parseval_def (e : HilbertBasis ℕ 𝕜 H) :
    example_41_i_g_parseval e = fun k ↦
      if Even k then RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)
      else RCLike.ofReal (K := 𝕜) ((k / 2 : ℕ) : ℝ) • e (k / 2) := by
  unfold example_41_i_g_parseval; rfl

/-- Pointwise evaluation of `example_41_i_g_parseval`. -/
@[simp] theorem example_41_i_g_parseval_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example_41_i_g_parseval e k =
      if Even k then RCLike.ofReal (K := 𝕜) (((k / 2 + 1 : ℕ) : ℝ)⁻¹) • e (k / 2)
      else RCLike.ofReal (K := 𝕜) ((k / 2 : ℕ) : ℝ) • e (k / 2) := by
  unfold example_41_i_g_parseval; rfl

/-- `(example_41_i_f e, example_41_i_g_parseval e)` is a Parseval biframe on `H`. -/
theorem example_41_i_isParsevalBiframe (e : HilbertBasis ℕ 𝕜 H) :
    IsParsevalBiframe 𝕜 (example_41_i_f e) (example_41_i_g_parseval e) := by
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
    have hf2 : example_41_i_f e (2 * m) = RCLike.ofReal (K := 𝕜) 1 • e m := by
      rw [example_41_i_f_apply, ite_eq_left_iff.mpr fun h ↦ (h hev).elim, hdiv, RCLike.ofReal_one,
        one_smul]
    have hg2 : example_41_i_g_parseval e (2 * m) = RCLike.ofReal (K := 𝕜) (a m) • e m := by
      rw [example_41_i_g_parseval_apply, ite_eq_left_iff.mpr fun h ↦ (h hev).elim, hdiv]
    rw [hf2, hg2, inner_ofReal_smul_prod, one_mul]
  · have hodd : ¬ Even (2 * m + 1) := by simp
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [example_41_i_f_apply, example_41_i_g_parseval_apply,
      ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, ite_eq_right_iff.mpr fun h ↦ (hodd h).elim,
      hdiv, inner_ofReal_smul_prod]

/-- Bessel sequence `{(k + 1)⁻¹ e_k}` in Example `\ref{41}`(ii). -/
noncomputable def example_41_ii_f (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k

/-- Definitional equation for `example_41_ii_f`. -/
theorem example_41_ii_f_def (e : HilbertBasis ℕ 𝕜 H) :
    example_41_ii_f e = fun k ↦ RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k := by
  unfold example_41_ii_f; rfl

/-- Pointwise evaluation of `example_41_ii_f`. -/
@[simp] theorem example_41_ii_f_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example_41_ii_f e k = RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k := by
  unfold example_41_ii_f; rfl

/-- Non-Bessel sequence `{(k + 1) e_k}` in Example `\ref{41}`(ii). -/
noncomputable def example_41_ii_g (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k

/-- Definitional equation for `example_41_ii_g`. -/
theorem example_41_ii_g_def (e : HilbertBasis ℕ 𝕜 H) :
    example_41_ii_g e = fun k ↦ RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k := by
  unfold example_41_ii_g; rfl

/-- Pointwise evaluation of `example_41_ii_g`. -/
@[simp] theorem example_41_ii_g_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example_41_ii_g e k = RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k := by
  unfold example_41_ii_g; rfl

/-- `example_41_ii_f e` is a Bessel family with bound `1`. -/
theorem example_41_ii_isBesselFamily_f (e : HilbertBasis ℕ 𝕜 H) :
    IsBesselFamily 𝕜 (example_41_ii_f e) 1 :=
  example_35_ii_isBesselFamily_f e

/-- `example_41_ii_g e` is not a Bessel family for any bound `B`. -/
theorem example_41_ii_not_isBesselFamily_g (e : HilbertBasis ℕ 𝕜 H) (B : ℝ) :
    ¬ IsBesselFamily 𝕜 (example_41_ii_g e) B := by
  rw [isBesselFamily_iff]; rintro ⟨_, hB⟩
  obtain ⟨m, hm⟩ := exists_nat_gt B
  obtain ⟨hsum, hle⟩ := hB (e m)
  have hle_m := hsum.le_tsum m (fun _ _ ↦ sq_nonneg _)
  rw [example_41_ii_g_apply, norm_ofReal_smul_inner_sq, hb_inner_self, norm_one, one_pow,
    mul_one] at hle_m
  rw [hb_norm_sq, mul_one] at hle
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
  have hmB : B < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  nlinarith

/-- `(example_41_ii_f e, example_41_ii_g e)` is a Parseval biframe on `H`
(Example `\ref{41}`(ii)). -/
theorem example_41_ii_isParsevalBiframe (e : HilbertBasis ℕ 𝕜 H) :
    IsParsevalBiframe 𝕜 (example_41_ii_f e) (example_41_ii_g e) := by
  rw [isParsevalBiframe_iff]
  exact diag_biframe_of_bounds e zero_lt_one zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩) fun x k ↦ by
    simp only [example_41_ii_f_apply, example_41_ii_g_apply, inner_ofReal_smul_prod,
      inv_mul_cancel₀ (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)]

end Example41

/-! ### Section 6 Examples (`\ref{71}`(ii), `\ref{54}`, `(Q_4)`, `\ref{58}`, and `\ref{72}`) -/

section Section6Examples

/-- Standard orthonormal basis `{(1, 0), (0, 1)}` of `ℝ²` in Example `\ref{71}`(ii). -/
noncomputable def example_71_ii_e : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- Definitional equation for `example_71_ii_e`. -/
theorem example_71_ii_e_def :
    example_71_ii_e = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] := by
  unfold example_71_ii_e; rfl

/-- Non-orthonormal b-Riesz basis `{(3, -1), (-1, 2)}` of `ℝ²` in Example `\ref{71}`(ii). -/
noncomputable def example_71_ii_f : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![3, -1], WithLp.toLp 2 ![-1, 2]]

/-- Definitional equation for `example_71_ii_f`. -/
theorem example_71_ii_f_def :
    example_71_ii_f = ![WithLp.toLp 2 ![3, -1], WithLp.toLp 2 ![-1, 2]] := by
  unfold example_71_ii_f; rfl

/-- `(example_71_ii_e, example_71_ii_f)` is a `(1, 4)`-biframe on `ℝ²` (Example `\ref{71}`(ii)). -/
theorem example_71_ii_isBiframeWithBounds :
    IsBiframeWithBounds ℝ example_71_ii_e example_71_ii_f 1 4 := by
  refine fin2_biframe_of_quad_bounds zero_lt_one (by norm_num) fun x ↦ ?_
  have hpoly : ⟪example_71_ii_e 0, x⟫_ℝ * ⟪x, example_71_ii_f 0⟫_ℝ +
      ⟪example_71_ii_e 1, x⟫_ℝ * ⟪x, example_71_ii_f 1⟫_ℝ =
      3 * x 0 ^ 2 - 2 * x 0 * x 1 + 2 * x 1 ^ 2 := by
    rw [example_71_ii_e_def, example_71_ii_f_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_vec2]; ring
  rw [hpoly]
  exact ⟨by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)],
    by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]⟩

/-- `example_71_ii_f` is not orthonormal (`‖f 0‖² = 10 ≠ 1`). -/
theorem example_71_ii_not_orthonormal_f : ¬ Orthonormal ℝ example_71_ii_f := by
  intro horth
  have hsq : ‖example_71_ii_f 0‖ ^ 2 = 1 := by rw [horth.1 0, one_pow]
  rw [norm_sq_vec2, example_71_ii_f_def] at hsq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq; norm_num at hsq

/-- First orthonormal basis `{(1, 0), (0, 1)}` of `ℝ²` in Example `\ref{54}`. -/
noncomputable def example_54_e : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- Definitional equation for `example_54_e`. -/
theorem example_54_e_def :
    example_54_e = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] := by
  unfold example_54_e; rfl

/-- Second orthonormal basis `{(0, 1), (1, 0)}` of `ℝ²` in Example `\ref{54}`. -/
noncomputable def example_54_delta : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0]]

/-- Definitional equation for `example_54_delta`. -/
theorem example_54_delta_def :
    example_54_delta = ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0]] := by
  unfold example_54_delta; rfl

/-- Riesz basis `{(0, 1), (1, 1)}` of `ℝ²` in Example `\ref{54}`. -/
noncomputable def example_54_f : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]

/-- Definitional equation for `example_54_f`. -/
theorem example_54_f_def :
    example_54_f = ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]] := by
  unfold example_54_f; rfl

/-- `(example_54_e, example_54_f)` is a pair frame on `ℝ²` (Example `\ref{54}`). -/
theorem example_54_isPairFrame_e : IsPairFrame ℝ example_54_e example_54_f := by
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

/-- `(example_54_delta, example_54_f)` is also a pair frame on `ℝ²` (Example `\ref{54}`). -/
theorem example_54_isPairFrame_delta : IsPairFrame ℝ example_54_delta example_54_f := by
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
noncomputable def example_q4_e : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- Definitional equation for `example_q4_e`. -/
theorem example_q4_e_def :
    example_q4_e = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] := by
  unfold example_q4_e; rfl

/-- First b-Riesz basis `{(3, 1), (1, 1)}` of `ℝ²` in the `(Q_4)` example. -/
noncomputable def example_q4_f : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![3, 1], WithLp.toLp 2 ![1, 1]]

/-- Definitional equation for `example_q4_f`. -/
theorem example_q4_f_def :
    example_q4_f = ![WithLp.toLp 2 ![3, 1], WithLp.toLp 2 ![1, 1]] := by
  unfold example_q4_f; rfl

/-- Second b-Riesz basis `{(2, -1), (-1, 1)}` of `ℝ²` in the `(Q_4)` example. -/
noncomputable def example_q4_g : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![2, -1], WithLp.toLp 2 ![-1, 1]]

/-- Definitional equation for `example_q4_g`. -/
theorem example_q4_g_def :
    example_q4_g = ![WithLp.toLp 2 ![2, -1], WithLp.toLp 2 ![-1, 1]] := by
  unfold example_q4_g; rfl

/-- `(example_q4_e, example_q4_f)` is a `(1 / 2, 4)`-biframe on `ℝ²` (`(Q_4)` example). -/
theorem example_q4_isBiframeWithBounds_ef :
    IsBiframeWithBounds ℝ example_q4_e example_q4_f (1 / 2) 4 := by
  refine fin2_biframe_of_quad_bounds (by norm_num) (by norm_num) fun x ↦ ?_
  have hpoly : ⟪example_q4_e 0, x⟫_ℝ * ⟪x, example_q4_f 0⟫_ℝ +
      ⟪example_q4_e 1, x⟫_ℝ * ⟪x, example_q4_f 1⟫_ℝ =
      3 * x 0 ^ 2 + 2 * x 0 * x 1 + x 1 ^ 2 := by
    rw [example_q4_e_def, example_q4_f_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_vec2]; ring
  rw [hpoly]
  exact ⟨by nlinarith [sq_nonneg (x 0 + (1 / 2 : ℝ) * x 1), sq_nonneg (x 0)],
    by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]⟩

/-- `(example_q4_e, example_q4_g)` is a `(1 / 4, 3)`-biframe on `ℝ²` (`(Q_4)` example). -/
theorem example_q4_isBiframeWithBounds_eg :
    IsBiframeWithBounds ℝ example_q4_e example_q4_g (1 / 4) 3 := by
  refine fin2_biframe_of_quad_bounds (by norm_num) (by norm_num) fun x ↦ ?_
  have hpoly : ⟪example_q4_e 0, x⟫_ℝ * ⟪x, example_q4_g 0⟫_ℝ +
      ⟪example_q4_e 1, x⟫_ℝ * ⟪x, example_q4_g 1⟫_ℝ =
      2 * x 0 ^ 2 - 2 * x 0 * x 1 + x 1 ^ 2 := by
    rw [example_q4_e_def, example_q4_g_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_vec2]; ring
  rw [hpoly]
  exact ⟨by nlinarith [sq_nonneg (x 1 - (4 / 3 : ℝ) * x 0), sq_nonneg (x 0)],
    by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]⟩

/-- Two b-Riesz bases need not form a biframe: `(example_q4_f, example_q4_g)` vanishes at
`(1, 5)` (`(Q_4)` example). -/
theorem example_q4_not_isBiframe_fg : ¬ IsBiframe ℝ example_q4_f example_q4_g := by
  refine fin2_not_isBiframe_of_root (vec2 1 5) (by simp) ?_
  rw [example_q4_f_def, example_q4_g_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_vec2, vec2_zero, vec2_one]; norm_num

section Example58

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Unbounded sequence `{(k + 1) e_k}` in Example `\ref{58}`. -/
noncomputable def example_58_f (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k

/-- Definitional equation for `example_58_f`. -/
theorem example_58_f_def (e : HilbertBasis ℕ 𝕜 H) :
    example_58_f e = fun k ↦ RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k := by
  unfold example_58_f; rfl

/-- Pointwise evaluation of `example_58_f`. -/
@[simp] theorem example_58_f_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example_58_f e k = RCLike.ofReal (K := 𝕜) ((k + 1 : ℕ) : ℝ) • e k := by
  unfold example_58_f; rfl

/-- Sequence `{(k + 1)⁻¹ e_k}` not bounded below in Example `\ref{58}`. -/
noncomputable def example_58_g (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) : H :=
  RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k

/-- Definitional equation for `example_58_g`. -/
theorem example_58_g_def (e : HilbertBasis ℕ 𝕜 H) :
    example_58_g e = fun k ↦ RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k := by
  unfold example_58_g; rfl

/-- Pointwise evaluation of `example_58_g`. -/
@[simp] theorem example_58_g_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example_58_g e k = RCLike.ofReal (K := 𝕜) (((k + 1 : ℕ) : ℝ)⁻¹) • e k := by
  unfold example_58_g; rfl

/-- `(example_58_f e, example_58_g e)` is a Parseval biframe on `H` (Example `\ref{58}`). -/
theorem example_58_isParsevalBiframe (e : HilbertBasis ℕ 𝕜 H) :
    IsParsevalBiframe 𝕜 (example_58_f e) (example_58_g e) :=
  (example_41_ii_isParsevalBiframe e).symm

/-- `example_58_f e` is not a b-Riesz basis relative to `e` (`(e, example_58_f e)` has no upper
biframe bound). -/
theorem example_58_not_isBiframe_ef (e : HilbertBasis ℕ 𝕜 H) :
    ¬ IsBiframe 𝕜 e (example_58_f e) := by
  rw [isBiframe_iff]; rintro ⟨A, B, hAB⟩
  obtain ⟨_, _, hquad⟩ := isBiframeWithBounds_iff.mp hAB
  obtain ⟨m, hm⟩ := exists_nat_gt B
  obtain ⟨S, hsum, _, hhi⟩ := hquad (e m)
  have hs := hasSum_single m (f := fun k : ℕ ↦ ⟪e k, e m⟫_𝕜 * ⟪e m, example_58_f e k⟫_𝕜)
    (fun k hk ↦ by simp [hb_inner_ne e hk])
  rw [example_58_f_apply, inner_ofReal_smul_right, hb_inner_self, one_mul, mul_one] at hs
  have hS_eq : S = ((m + 1 : ℕ) : ℝ) := RCLike.ofReal_injective (hsum.unique hs)
  rw [hb_norm_sq, mul_one, hS_eq] at hhi; push_cast at hhi; linarith

/-- `example_58_g e` is not a b-Riesz basis relative to `e` (`(e, example_58_g e)` has no lower
biframe bound). -/
theorem example_58_not_isBiframe_eg (e : HilbertBasis ℕ 𝕜 H) :
    ¬ IsBiframe 𝕜 e (example_58_g e) := by
  rw [isBiframe_iff]; rintro ⟨A, B, hAB⟩
  obtain ⟨hA, _, hquad⟩ := isBiframeWithBounds_iff.mp hAB
  obtain ⟨m, hm⟩ := exists_nat_gt A⁻¹
  obtain ⟨S, hsum, hlo, _⟩ := hquad (e m)
  have hs := hasSum_single m (f := fun k : ℕ ↦ ⟪e k, e m⟫_𝕜 * ⟪e m, example_58_g e k⟫_𝕜)
    (fun k hk ↦ by simp [hb_inner_ne e hk])
  rw [example_58_g_apply, inner_ofReal_smul_right, hb_inner_self, one_mul, mul_one] at hs
  have hS_eq : S = ((m + 1 : ℕ) : ℝ)⁻¹ := RCLike.ofReal_injective (hsum.unique hs)
  rw [hb_norm_sq, mul_one, hS_eq] at hlo
  have hlt : ((m + 1 : ℕ) : ℝ)⁻¹ < A := by
    rw [inv_lt_comm₀ (by positivity) hA]; push_cast; linarith
  linarith

end Example58

/-- Standard orthonormal basis `{(1, 0), (0, 1)}` of `ℝ²` in Example `\ref{72}`. -/
noncomputable def example_72_e : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- Definitional equation for `example_72_e`. -/
theorem example_72_e_def :
    example_72_e = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] := by
  unfold example_72_e; rfl

/-- The b-Riesz basis `{(3, -1), (-1, 2)}` of `ℝ²` in Example `\ref{72}`. -/
noncomputable def example_72_f : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![3, -1], WithLp.toLp 2 ![-1, 2]]

/-- Definitional equation for `example_72_f`. -/
theorem example_72_f_def :
    example_72_f = ![WithLp.toLp 2 ![3, -1], WithLp.toLp 2 ![-1, 2]] := by
  unfold example_72_f; rfl

/-- The non-b-Riesz basis `{(0, 1 / 5), (-1, 13 / 5)}` of `ℝ²` in Example `\ref{72}`. -/
noncomputable def example_72_g : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 1 / 5], WithLp.toLp 2 ![-1, 13 / 5]]

/-- Definitional equation for `example_72_g`. -/
theorem example_72_g_def :
    example_72_g = ![WithLp.toLp 2 ![0, 1 / 5], WithLp.toLp 2 ![-1, 13 / 5]] := by
  unfold example_72_g; rfl

/-- `(example_72_e, example_72_f)` is a biframe on `ℝ²` (`example_72_f ∈ [example_72_e]`). -/
theorem example_72_isBiframe_ef : IsBiframe ℝ example_72_e example_72_f :=
  example_71_ii_isBiframeWithBounds.isBiframe

/-- `(example_72_e, example_72_g)` is not a biframe on `ℝ²` (vanishes at `(13 / 4, 1)`). -/
theorem example_72_not_isBiframe_eg : ¬ IsBiframe ℝ example_72_e example_72_g := by
  refine fin2_not_isBiframe_of_root (vec2 (13 / 4) 1) (by simp) ?_
  rw [example_72_e_def, example_72_g_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_vec2, vec2_zero, vec2_one]; norm_num

/-- `(example_72_f, example_72_g)` is a `(1 / 6, 7)`-biframe on `ℝ²` (Example `\ref{72}`). -/
theorem example_72_isBiframeWithBounds_fg :
    IsBiframeWithBounds ℝ example_72_f example_72_g (1 / 6) 7 := by
  refine fin2_biframe_of_quad_bounds (by norm_num) (by norm_num) fun x ↦ ?_
  have hpoly : ⟪example_72_f 0, x⟫_ℝ * ⟪x, example_72_g 0⟫_ℝ +
      ⟪example_72_f 1, x⟫_ℝ * ⟪x, example_72_g 1⟫_ℝ =
      x 0 ^ 2 + 5 * x 1 ^ 2 - 4 * x 0 * x 1 := by
    rw [example_72_f_def, example_72_g_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_vec2]; ring
  rw [hpoly]
  exact ⟨by nlinarith [sq_nonneg (x 0 - (12 / 5 : ℝ) * x 1), sq_nonneg (x 1)],
    by nlinarith [sq_nonneg (x 0 + (1 / 3 : ℝ) * x 1), sq_nonneg (x 1)]⟩

end Section6Examples

end Papers.arxiv_2405_16990
