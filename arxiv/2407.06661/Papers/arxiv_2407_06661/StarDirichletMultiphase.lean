module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661 (v1), https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06661.StarDirichlet

/-!
# General Multiphase Dirichlet Star-Graph Networks

This module formalizes Section 2.2 of Ammari--Bonnetier--Duca (`arXiv:2407.06661v1`), proving
pointwise Young-inequality $T$-coercivity and unique weak solvability for equilateral and general
unequal-length multiphase star networks with variable continuous and broken Sobolev
`StarH1Hat` conductivities (Theorem 2.3 and Corollary 2.4), together with a concrete inhomogeneous
3-edge non-constant $\widehat{H}^1$ witness.

## Main declarations

* Equilateral multiphase $T$-coercivity and well-posedness:
  `Papers.arxiv_2407_06661.isTCoercive_starDirichletForm_equilateral` and
  `Papers.arxiv_2407_06661.existsUnique_starDirichlet_multiphase_equilateral`.
* General unequal-length multiphase $T$-coercivity and well-posedness (continuous and
  $\widehat{H}^1$ conductivities):
  `Papers.arxiv_2407_06661.isTCoercive_starDirichletForm_multiphase`,
  `Papers.arxiv_2407_06661.existsUnique_starDirichlet_multiphase`,
  `Papers.arxiv_2407_06661.isTCoercive_starDirichletForm_multiphase_h1`, and
  `Papers.arxiv_2407_06661.existsUnique_starDirichlet_multiphase_h1`.
* Concrete non-constant $\widehat{H}^1$ 3-edge witness:
  `Papers.arxiv_2407_06661.threeEdgeWitnessConductivity`,
  `Papers.arxiv_2407_06661.threeEdgeWitnessConductivity_trace0_ne_traceL`, and
  `Papers.arxiv_2407_06661.existsUnique_starDirichlet_threeEdgeWitness`.

## Source correspondence

* Section 2.2, Theorem 2.3: equilateral multiphase star networks with
  variable conductivities (`isTCoercive_starDirichletForm_equilateral`,
  `existsUnique_starDirichlet_multiphase_equilateral`).
* Section 2.2, Corollary 2.4: general multiphase star networks with
  arbitrary edge lengths and continuous or $\widehat{H}^1(\mathscr{S})$ conductivities
  (`existsUnique_starDirichlet_multiphase`, `existsUnique_starDirichlet_multiphase_h1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### Pointwise quadratic Young-inequality estimates and Theorem 2.3 -/

private theorem integrableOn_mul_edgeL2 {L : ℝ} (f g : EdgeL2 L) :
    Integrable (fun x ↦ f x * g x) (volume.restrict (Ioo 0 L)) :=
  memLp_one_iff_integrable.mp <|
    (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 (Lp.memLp f) (Lp.memLp g)

private theorem integrableOn_projIcc_mul_edgeL2 {L : ℝ} (hL : 0 ≤ L) (κ : C(Icc 0 L, ℝ))
    (f g : EdgeL2 L) :
    Integrable (fun x ↦ κ (projIcc 0 L hL x) * f x * g x) (volume.restrict (Ioo 0 L)) := by
  refine ((ContinuousLinearMap.mul ℝ ℝ).integrable_of_bilin_of_bdd_left ‖κ‖
    (κ.continuous.comp continuous_projIcc).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm κ (projIcc 0 L hL x))
    (integrableOn_mul_edgeL2 f g)).congr (Eventually.of_forall fun _ ↦ by simp [mul_assoc])

private theorem finset_sup'_const {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ)
    {c : ℝ} (hf : ∀ x ∈ s, f x = c) : s.sup' hs f = c := by
  refine le_antisymm ((Finset.sup'_le_iff hs f).mpr fun x hx ↦ (hf x hx).le) ?_
  obtain ⟨x₀, hx₀⟩ := hs; exact (hf x₀ hx₀).symm.le.trans (Finset.le_sup' f hx₀)

private theorem disjoint_starPosEdges_starNegEdges (N D : ℕ) :
    Disjoint ({l : Fin N | l.val < D} : Finset (Fin N))
      ({l : Fin N | D ≤ l.val} : Finset (Fin N)) :=
  Finset.disjoint_left.mpr fun _ hl1 hl2 ↦
    (not_lt_of_ge (Finset.mem_filter.mp hl2).2) (Finset.mem_filter.mp hl1).2

private theorem starPosEdges_union_starNegEdges (N D : ℕ) :
    ({l : Fin N | l.val < D} : Finset (Fin N)) ∪
      ({l : Fin N | D ≤ l.val} : Finset (Fin N)) = Finset.univ := by
  ext l; simp [lt_or_ge l.val D]

private theorem card_starPosEdges {N D : ℕ} (hDN : D < N) :
    ({l : Fin N | l.val < D} : Finset (Fin N)).card = D := by
  have hEq : ({l : Fin N | l.val < D} : Finset (Fin N)) =
      Finset.univ.map (Fin.castLEEmb hDN.le) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.coe_castLEEmb]
    exact ⟨fun hl ↦ ⟨⟨l.val, hl⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
  rw [hEq, Finset.card_map, Finset.card_fin]

private theorem cast_card_starNegEdges {N D : ℕ} (hDN : D < N) :
    (({l : Fin N | D ≤ l.val} : Finset (Fin N)).card : ℝ) = (N : ℝ) - (D : ℝ) := by
  have hsum := Finset.card_union_of_disjoint (disjoint_starPosEdges_starNegEdges N D)
  rw [starPosEdges_union_starNegEdges, Finset.card_fin, card_starPosEdges hDN] at hsum
  have hc : ({l : Fin N | D ≤ l.val} : Finset (Fin N)).card = N - D := by omega
  rw [hc, Nat.cast_sub hDN.le]

private theorem exists_pos_quadratic_lower_bound {N : ℕ} {A B : Finset (Fin N)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    {I_bound S_bound : Fin N → ℝ} (hI : ∀ i, 0 < I_bound i) (hIS : ∀ i, I_bound i ≤ S_bound i)
    (hK : B.sup' hB S_bound * ∑ j ∈ A, (1 / I_bound j) < (A.card : ℝ) ^ 2 / (B.card : ℝ)) :
    ∃ c₀ > 0, ∀ w d : Fin N → ℝ, (∀ i, I_bound i ≤ w i ∧ w i ≤ S_bound i) →
      c₀ * ∑ i : Fin N, d i ^ 2 ≤ (∑ i : Fin N, w i * d i ^ 2) -
        (2 / (A.card : ℝ)) * ∑ l ∈ B, ∑ j ∈ A, w l * d l * d j := by
  let a : ℝ := (A.card : ℝ); let b : ℝ := (B.card : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr hA.card_pos
  have hb : 0 < b := Nat.cast_pos.mpr hB.card_pos
  have hS_pos : ∀ i, 0 < S_bound i := fun i ↦ lt_of_lt_of_le (hI i) (hIS i)
  let S_sup : ℝ := B.sup' hB S_bound
  obtain ⟨b₀, hb₀⟩ := hB
  have hS_sup_pos : 0 < S_sup := lt_of_lt_of_le (hS_pos b₀) (Finset.le_sup' S_bound hb₀)
  have hsumA_pos : 0 < ∑ j ∈ A, (1 / I_bound j) :=
    Finset.sum_pos (fun j _ ↦ one_div_pos.mpr (hI j)) hA
  let K : ℝ := S_sup * ∑ j ∈ A, (1 / I_bound j)
  have hK_pos : 0 < K := mul_pos hS_sup_pos hsumA_pos
  let r : ℝ := K * b / a ^ 2
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := (div_lt_one (by positivity)).mpr ((lt_div_iff₀ hb).mp hK)
  let ε : ℝ := (1 - r) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have h1ε_pos : 0 < 1 - ε := by dsimp [ε]; linarith
  have hr_lt_1ε : r < 1 - ε := by dsimp [ε]; linarith
  let δ : ℝ := 1 - r / (1 - ε)
  have hδ_pos : 0 < δ := sub_pos.mpr ((div_lt_one h1ε_pos).mpr hr_lt_1ε)
  let cA : ℝ := A.inf' hA fun j ↦ I_bound j * ε
  let cB : ℝ := B.inf' ⟨b₀, hb₀⟩ fun l ↦ δ * I_bound l
  refine ⟨min cA cB, lt_min ((Finset.lt_inf'_iff hA).mpr fun j _ ↦ mul_pos (hI j) hε_pos)
    ((Finset.lt_inf'_iff ⟨b₀, hb₀⟩).mpr fun l _ ↦ mul_pos hδ_pos (hI l)), fun w d hw ↦ ?_⟩
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ (hI i).le.trans (hw i).1
  let η : Fin N → Fin N → ℝ := fun j l ↦ S_bound l * b / (I_bound j * a * (1 - ε))
  have hη_pos : ∀ j l, 0 < η j l := fun j l ↦
    div_pos (mul_pos (hS_pos l) hb) (mul_pos (mul_pos (hI j) ha) h1ε_pos)
  have hyoung : ∀ j l, 2 * (w l * d l * d j) ≤ w l * η j l * d l ^ 2 + (w l / η j l) * d j ^ 2 := by
    intro j l
    have hsq : 0 ≤ w l * ((η j l * d l - d j) ^ 2 / η j l) :=
      mul_nonneg (hw_nonneg l) (div_nonneg (sq_nonneg _) (hη_pos j l).le)
    have hid : w l * η j l * d l ^ 2 + (w l / η j l) * d j ^ 2 - 2 * (w l * d l * d j) =
        w l * ((η j l * d l - d j) ^ 2 / η j l) := by
      have hη0 := (hη_pos j l).ne'; field_simp [hη0]; ring
    linarith
  have hcross : (2 / a) * ∑ l ∈ B, ∑ j ∈ A, w l * d l * d j ≤
      (∑ j ∈ A, ((1 / a) * ∑ l ∈ B, w l / η j l) * d j ^ 2) +
        (∑ l ∈ B, ((1 / a) * ∑ j ∈ A, η j l) * (w l * d l ^ 2)) := by
    have h1 : 2 * ∑ l ∈ B, ∑ j ∈ A, w l * d l * d j ≤
        ∑ l ∈ B, ∑ j ∈ A, (w l * η j l * d l ^ 2 + (w l / η j l) * d j ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hyoung j l
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / a by positivity)
    have hsplit : (1 / a) * ∑ l ∈ B, ∑ j ∈ A, (w l * η j l * d l ^ 2 + (w l / η j l) * d j ^ 2) =
        (∑ j ∈ A, ((1 / a) * ∑ l ∈ B, w l / η j l) * d j ^ 2) +
          (∑ l ∈ B, ((1 / a) * ∑ j ∈ A, η j l) * (w l * d l ^ 2)) := by
      simp_rw [Finset.sum_add_distrib]
      rw [mul_add, add_comm,
        Finset.sum_comm (s := B) (t := A) (f := fun l j ↦ (w l / η j l) * d j ^ 2)]
      congr 1
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, mul_assoc]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hl_eq : (∑ j ∈ A, w l * η j l * d l ^ 2) = (∑ j ∈ A, η j l) * (w l * d l ^ 2) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hl_eq, mul_assoc]
    linarith [show (2 / a) * ∑ l ∈ B, ∑ j ∈ A, w l * d l * d j =
      (1 / a) * (2 * ∑ l ∈ B, ∑ j ∈ A, w l * d l * d j) by ring]
  have hcoefA : ∀ j ∈ A, min cA cB ≤ w j - (1 / a) * ∑ l ∈ B, w l / η j l := by
    intro j hj; have hIj := hI j
    have hterm : ∀ l ∈ B, w l / η j l ≤ I_bound j * a * (1 - ε) / b := fun l _ ↦ by
      have heq : w l / η j l = (w l / S_bound l) * (I_bound j * a * (1 - ε) / b) := by
        dsimp [η]; field_simp [(hS_pos l).ne', hb.ne']
      rw [heq]; exact mul_le_of_le_one_left (by positivity) ((div_le_one (hS_pos l)).mpr (hw l).2)
    have hsumB : (1 / a) * ∑ l ∈ B, w l / η j l ≤ I_bound j * (1 - ε) := by
      calc (1 / a) * ∑ l ∈ B, w l / η j l
          ≤ (1 / a) * ∑ _l ∈ B, (I_bound j * a * (1 - ε) / b) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = I_bound j * (1 - ε) := by
            rw [Finset.sum_const, nsmul_eq_mul]; change (1 / a) * (b * _) = _
            field_simp [ha.ne', hb.ne']
    have hcA := (min_le_left cA cB).trans (Finset.inf'_le (fun i ↦ I_bound i * ε) hj)
    linarith [(hw j).1]
  have hcoefB : ∀ l ∈ B, min cA cB ≤ (1 - (1 / a) * ∑ j ∈ A, η j l) * w l := by
    intro l hl
    have hSl : S_bound l ≤ S_sup := Finset.le_sup' S_bound hl
    have hterm : ∀ j ∈ A, η j l ≤ (S_sup * b / (a * (1 - ε))) * (1 / I_bound j) := fun j _ ↦ by
      have hIj := hI j
      have heq : η j l = (S_bound l * b / (a * (1 - ε))) * (1 / I_bound j) := by
        dsimp [η]; field_simp [hIj.ne', ha.ne', h1ε_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSl hb.le) (by positivity))
        (by positivity)
    have hsumA : (1 / a) * ∑ j ∈ A, η j l ≤ r / (1 - ε) := by
      calc (1 / a) * ∑ j ∈ A, η j l
          ≤ (1 / a) * ∑ j ∈ A, (S_sup * b / (a * (1 - ε))) * (1 / I_bound j) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = r / (1 - ε) := by
            rw [← Finset.mul_sum]; dsimp [r, K]; field_simp [ha.ne', h1ε_pos.ne']
    have hδ_le : δ ≤ 1 - (1 / a) * ∑ j ∈ A, η j l := by dsimp [δ]; linarith
    exact ((min_le_right cA cB).trans (Finset.inf'_le (fun i ↦ δ * I_bound i) hl)).trans
      (mul_le_mul hδ_le (hw l).1 (hI l).le (hδ_pos.le.trans hδ_le))
  have hsplit_all : ∀ f : Fin N → ℝ, (∑ i : Fin N, f i) = (∑ j ∈ A, f j) + ∑ l ∈ B, f l :=
    fun f ↦ by rw [← Finset.sum_union hdisj, huniv]
  rw [hsplit_all, hsplit_all, mul_add]
  have hleA : min cA cB * ∑ j ∈ A, d j ^ 2 ≤
      (∑ j ∈ A, w j * d j ^ 2) - ∑ j ∈ A, ((1 / a) * ∑ l ∈ B, w l / η j l) * d j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_right (hcoefA j hj) (sq_nonneg _)).trans_eq ?_
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hleB : min cA cB * ∑ l ∈ B, d l ^ 2 ≤
      (∑ l ∈ B, w l * d l ^ 2) - ∑ l ∈ B, ((1 / a) * ∑ j ∈ A, η j l) * (w l * d l ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun l hl ↦
      mul_le_mul_of_nonneg_right (hcoefB l hl) (sq_nonneg _)).trans_eq ?_
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private theorem coeFn_finset_sum_edgeL2 {ι : Type*} {L : ℝ} (s : Finset ι) (g : ι → EdgeL2 L) :
    (∑ i ∈ s, g i : EdgeL2 L) =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L))).mono fun _ hx ↦ by simpa using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private theorem exists_tCoercive_of_ae_deriv_sq_le {N : ℕ} {L₀ : ℝ} (hL₀ : 0 < L₀)
    (k : Fin N → C(Icc 0 L₀, ℝ))
    (T : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) ≃L[ℝ]
      StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hae : ∀ ψ : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀),
      ∀ᵐ x ∂volume.restrict (Ioo 0 L₀),
        c₀ * ∑ i : Fin N, edgeDerivL2 L₀ (ψ.val i) x ^ 2 ≤
          ∑ l : Fin N, k l (projIcc 0 L₀ hL₀.le x) *
            edgeDerivL2 L₀ (ψ.val l) x * edgeDerivL2 L₀ ((T ψ).val l) x) :
    ∃ T' : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) ≃L[ℝ]
        StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀),
      ∃ c > 0, ∀ ψ, c * ‖ψ‖ ^ 2 ≤
        starDirichletForm (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) k ψ (T' ψ) := by
  have h1L0 : 0 < 1 + L₀ ^ 2 := by positivity
  refine ⟨T, c₀ / (1 + L₀ ^ 2), div_pos hc₀ h1L0, fun ψ ↦ ?_⟩
  have hint_sq : ∀ i : Fin N, Integrable (fun x ↦ edgeDerivL2 L₀ (ψ.val i) x ^ 2)
      (volume.restrict (Ioo 0 L₀)) := fun i ↦ by
    simpa [sq] using integrableOn_mul_edgeL2 (edgeDerivL2 L₀ (ψ.val i)) (edgeDerivL2 L₀ (ψ.val i))
  have hint_rhs : ∀ l : Fin N, Integrable
      (fun x ↦ k l (projIcc 0 L₀ hL₀.le x) *
        edgeDerivL2 L₀ (ψ.val l) x * edgeDerivL2 L₀ ((T ψ).val l) x)
      (volume.restrict (Ioo 0 L₀)) := fun l ↦
    integrableOn_projIcc_mul_edgeL2 hL₀.le (k l) (edgeDerivL2 L₀ (ψ.val l))
      (edgeDerivL2 L₀ ((T ψ).val l))
  have hmono := integral_mono_ae
    ((integrable_finsetSum Finset.univ fun i _ ↦ hint_sq i).const_mul c₀)
    (integrable_finsetSum Finset.univ fun l _ ↦ hint_rhs l) (hae ψ)
  have hint_norm : ∫ x in Ioo 0 L₀, c₀ * ∑ i : Fin N, edgeDerivL2 L₀ (ψ.val i) x ^ 2 =
      c₀ * ∑ i : Fin N, ‖edgeDerivL2 L₀ (ψ.val i)‖ ^ 2 := by
    rw [MeasureTheory.integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_sq i]
    exact congrArg (c₀ * ·) (Finset.sum_congr rfl fun i _ ↦ (norm_edgeL2_sq_eq_setIntegral _).symm)
  have hpoinc := norm_starH10_sq_le_sum_edgeDerivL2_sq (M := L₀) (fun _ ↦ le_rfl) ψ
  calc (c₀ / (1 + L₀ ^ 2)) * ‖ψ‖ ^ 2
      ≤ (c₀ / (1 + L₀ ^ 2)) * ((1 + L₀ ^ 2) * ∑ i : Fin N, ‖edgeDerivL2 L₀ (ψ.val i)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hpoinc (by positivity)
    _ = c₀ * ∑ i : Fin N, ‖edgeDerivL2 L₀ (ψ.val i)‖ ^ 2 := by field_simp [h1L0.ne']
    _ ≤ starDirichletForm (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) k ψ (T ψ) := by
        rw [← hint_norm, starDirichletForm_apply,
          ← integral_finsetSum Finset.univ fun l _ ↦ hint_rhs l]
        exact hmono

private theorem exists_tCoercive_starDirichletForm_equilateral_case1 {N D : ℕ} (hD : 1 ≤ D)
    (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀) {k : Fin N → C(Icc 0 L₀, ℝ)}
    {I_bound S_bound : Fin N → ℝ} (hI_pos : ∀ j, 0 < I_bound j)
    (hk_pos : ∀ j (x : Icc 0 L₀), j.val < D → 0 < k j x)
    (hk_neg : ∀ j (x : Icc 0 L₀), D ≤ j.val → k j x < 0)
    (hk_bounds : ∀ j (x : Icc 0 L₀), I_bound j ≤ |k j x| ∧ |k j x| ≤ S_bound j)
    (hcase1 : ({l : Fin N | D ≤ l.val} : Finset (Fin N)).sup' (starNegEdges_nonempty hDN) S_bound *
        ∑ l ∈ ({l : Fin N | l.val < D} : Finset (Fin N)), (1 / I_bound l) <
      (D : ℝ) ^ 2 / ((N : ℝ) - (D : ℝ))) :
    ∃ T' : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) ≃L[ℝ]
        StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀),
      ∃ c > 0, ∀ ψ, c * ‖ψ‖ ^ 2 ≤
        starDirichletForm (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) k ψ (T' ψ) := by
  let Spos : Finset (Fin N) := {l : Fin N | l.val < D}
  let Sneg : Finset (Fin N) := {l : Fin N | D ≤ l.val}
  have x₀ : Icc 0 L₀ := ⟨0, left_mem_Icc.mpr hL₀.le⟩
  have hK1 : Sneg.sup' (starNegEdges_nonempty hDN) S_bound * ∑ j ∈ Spos, (1 / I_bound j) <
      (Spos.card : ℝ) ^ 2 / (Sneg.card : ℝ) := by
    rwa [card_starPosEdges hDN, cast_card_starNegEdges hDN]
  obtain ⟨c₀, hc₀_pos, hquad⟩ := exists_pos_quadratic_lower_bound
    (starPosEdges_nonempty hD hDN) (starNegEdges_nonempty hDN)
    (disjoint_starPosEdges_starNegEdges N D) (starPosEdges_union_starNegEdges N D) hI_pos
    (fun i ↦ (hk_bounds i x₀).1.trans (hk_bounds i x₀).2) hK1
  refine exists_tCoercive_of_ae_deriv_sq_le hL₀ k (starT1Equiv hD hDN hL₀) hc₀_pos fun ψ ↦ ?_
  have hae_T1 : ∀ l : Fin N, ∀ᵐ x ∂volume.restrict (Ioo 0 L₀),
      k l (projIcc 0 L₀ hL₀.le x) * edgeDerivL2 L₀ (ψ.val l) x *
          edgeDerivL2 L₀ ((starT1Equiv hD hDN hL₀ ψ).val l) x =
        if l.val < D then |k l (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val l) x ^ 2
        else |k l (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val l) x ^ 2 -
          (2 / (D : ℝ)) * ∑ j ∈ Spos, |k l (projIcc 0 L₀ hL₀.le x)| *
            edgeDerivL2 L₀ (ψ.val l) x * edgeDerivL2 L₀ (ψ.val j) x := fun l ↦ by
    have hTl := starT1Equiv_coe_apply hD hDN hL₀ ψ l
    split_ifs with hl
    · simp only [hl, ↓reduceIte] at hTl; rw [hTl]
      exact Eventually.of_forall fun x ↦ by rw [abs_of_pos (hk_pos l _ hl)]; ring
    · simp only [hl, ↓reduceIte] at hTl
      rw [show edgeDerivL2 L₀ ((starT1Equiv hD hDN hL₀ ψ).val l) = -edgeDerivL2 L₀ (ψ.val l) +
          ((2 : ℝ) / (D : ℝ)) • ∑ j ∈ Spos, edgeDerivL2 L₀ (ψ.val j) by
        rw [hTl, map_add, map_neg, map_smul, map_sum]]
      filter_upwards [Lp.coeFn_add (-edgeDerivL2 L₀ (ψ.val l))
          (((2 : ℝ) / (D : ℝ)) • ∑ j ∈ Spos, edgeDerivL2 L₀ (ψ.val j)),
        Lp.coeFn_neg (edgeDerivL2 L₀ (ψ.val l)),
        Lp.coeFn_smul ((2 : ℝ) / (D : ℝ)) (∑ j ∈ Spos, edgeDerivL2 L₀ (ψ.val j)),
        coeFn_finset_sum_edgeL2 Spos (fun j ↦ edgeDerivL2 L₀ (ψ.val j))]
        with x hadd hneg hsmul hsum
      have hkl : k l (projIcc 0 L₀ hL₀.le x) = -|k l (projIcc 0 L₀ hL₀.le x)| := by
        rw [abs_of_neg (hk_neg l _ (not_lt.mp hl)), neg_neg]
      rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hsmul, Pi.smul_apply, smul_eq_mul, hsum]
      nth_rw 1 [hkl]
      rw [← Finset.mul_sum]; ring
  filter_upwards [ae_all_iff.mpr hae_T1] with x hx
  have hrew := Finset.sum_congr (s₁ := Finset.univ) rfl fun l _ ↦ hx l
  have hpos_eq : (∑ l ∈ Spos, if l.val < D then
        |k l (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val l) x ^ 2
      else |k l (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val l) x ^ 2 -
        (2 / (D : ℝ)) * ∑ j ∈ Spos, |k l (projIcc 0 L₀ hL₀.le x)| *
          edgeDerivL2 L₀ (ψ.val l) x * edgeDerivL2 L₀ (ψ.val j) x) =
      ∑ l ∈ Spos, |k l (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val l) x ^ 2 :=
    Finset.sum_congr rfl fun l hl ↦ by simp [(Finset.mem_filter.mp hl).2]
  have hneg_eq : (∑ l ∈ Sneg, if l.val < D then
        |k l (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val l) x ^ 2
      else |k l (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val l) x ^ 2 -
        (2 / (D : ℝ)) * ∑ j ∈ Spos, |k l (projIcc 0 L₀ hL₀.le x)| *
          edgeDerivL2 L₀ (ψ.val l) x * edgeDerivL2 L₀ (ψ.val j) x) =
      (∑ l ∈ Sneg, |k l (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val l) x ^ 2) -
        (2 / (D : ℝ)) * ∑ l ∈ Sneg, ∑ j ∈ Spos, |k l (projIcc 0 L₀ hL₀.le x)| *
          edgeDerivL2 L₀ (ψ.val l) x * edgeDerivL2 L₀ (ψ.val j) x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l hl ↦ by simp [not_lt.mpr (Finset.mem_filter.mp hl).2]
  have hsum_eq : (∑ l : Fin N, k l (projIcc 0 L₀ hL₀.le x) *
        edgeDerivL2 L₀ (ψ.val l) x * edgeDerivL2 L₀ ((starT1Equiv hD hDN hL₀ ψ).val l) x) =
      (∑ i : Fin N, |k i (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val i) x ^ 2) -
        (2 / (Spos.card : ℝ)) * ∑ l ∈ Sneg, ∑ j ∈ Spos,
          |k l (projIcc 0 L₀ hL₀.le x)| *
            edgeDerivL2 L₀ (ψ.val l) x * edgeDerivL2 L₀ (ψ.val j) x := by
    rw [hrew, ← starPosEdges_union_starNegEdges N D,
      Finset.sum_union (disjoint_starPosEdges_starNegEdges N D),
      Finset.sum_union (disjoint_starPosEdges_starNegEdges N D), card_starPosEdges hDN,
      hpos_eq, hneg_eq]
    ring
  rw [hsum_eq]
  exact hquad (fun i ↦ |k i (projIcc 0 L₀ hL₀.le x)|)
    (fun i ↦ edgeDerivL2 L₀ (ψ.val i) x) (fun i ↦ hk_bounds i _)

private theorem exists_tCoercive_starDirichletForm_equilateral_case2 {N D : ℕ} (hD : 1 ≤ D)
    (hDN : D < N) {L₀ : ℝ} (hL₀ : 0 < L₀) {k : Fin N → C(Icc 0 L₀, ℝ)}
    {I_bound S_bound : Fin N → ℝ} (hI_pos : ∀ j, 0 < I_bound j)
    (hk_pos : ∀ j (x : Icc 0 L₀), j.val < D → 0 < k j x)
    (hk_neg : ∀ j (x : Icc 0 L₀), D ≤ j.val → k j x < 0)
    (hk_bounds : ∀ j (x : Icc 0 L₀), I_bound j ≤ |k j x| ∧ |k j x| ≤ S_bound j)
    (hcase2 :
      ({l : Fin N | l.val < D} : Finset (Fin N)).sup' (starPosEdges_nonempty hD hDN) S_bound *
        ∑ l ∈ ({l : Fin N | D ≤ l.val} : Finset (Fin N)), (1 / I_bound l) <
      ((N : ℝ) - (D : ℝ)) ^ 2 / (D : ℝ)) :
    ∃ T' : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) ≃L[ℝ]
        StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀),
      ∃ c > 0, ∀ ψ, c * ‖ψ‖ ^ 2 ≤
        starDirichletForm (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) k ψ (T' ψ) := by
  let Spos : Finset (Fin N) := {l : Fin N | l.val < D}
  let Sneg : Finset (Fin N) := {l : Fin N | D ≤ l.val}
  have x₀ : Icc 0 L₀ := ⟨0, left_mem_Icc.mpr hL₀.le⟩
  have hK2 : Spos.sup' (starPosEdges_nonempty hD hDN) S_bound * ∑ j ∈ Sneg, (1 / I_bound j) <
      (Sneg.card : ℝ) ^ 2 / (Spos.card : ℝ) := by
    rwa [card_starPosEdges hDN, cast_card_starNegEdges hDN]
  obtain ⟨c₀, hc₀_pos, hquad⟩ := exists_pos_quadratic_lower_bound
    (starNegEdges_nonempty hDN) (starPosEdges_nonempty hD hDN)
    (disjoint_starPosEdges_starNegEdges N D).symm
    (by rw [Finset.union_comm]; exact starPosEdges_union_starNegEdges N D) hI_pos
    (fun i ↦ (hk_bounds i x₀).1.trans (hk_bounds i x₀).2) hK2
  refine exists_tCoercive_of_ae_deriv_sq_le hL₀ k (starT2Equiv hD hDN hL₀) hc₀_pos fun ψ ↦ ?_
  have hae_T2 : ∀ l : Fin N, ∀ᵐ x ∂volume.restrict (Ioo 0 L₀),
      k l (projIcc 0 L₀ hL₀.le x) * edgeDerivL2 L₀ (ψ.val l) x *
          edgeDerivL2 L₀ ((starT2Equiv hD hDN hL₀ ψ).val l) x =
        if l.val < D then
          |k l (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val l) x ^ 2 -
            (2 / ((N : ℝ) - (D : ℝ))) * ∑ j ∈ Sneg,
              |k l (projIcc 0 L₀ hL₀.le x)| *
                edgeDerivL2 L₀ (ψ.val l) x * edgeDerivL2 L₀ (ψ.val j) x
        else |k l (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val l) x ^ 2 := fun l ↦ by
    have hTl := starT2Equiv_coe_apply hD hDN hL₀ ψ l
    split_ifs with hl
    · simp only [hl, ↓reduceIte] at hTl
      rw [show edgeDerivL2 L₀ ((starT2Equiv hD hDN hL₀ ψ).val l) = edgeDerivL2 L₀ (ψ.val l) -
          ((2 : ℝ) / ((N : ℝ) - (D : ℝ))) • ∑ j ∈ Sneg, edgeDerivL2 L₀ (ψ.val j) by
        rw [hTl, map_sub, map_smul, map_sum]]
      filter_upwards [Lp.coeFn_sub (edgeDerivL2 L₀ (ψ.val l))
          (((2 : ℝ) / ((N : ℝ) - (D : ℝ))) • ∑ j ∈ Sneg, edgeDerivL2 L₀ (ψ.val j)),
        Lp.coeFn_smul ((2 : ℝ) / ((N : ℝ) - (D : ℝ))) (∑ j ∈ Sneg, edgeDerivL2 L₀ (ψ.val j)),
        coeFn_finset_sum_edgeL2 Sneg (fun j ↦ edgeDerivL2 L₀ (ψ.val j))]
        with x hsub hsmul hsum
      have hkl : k l (projIcc 0 L₀ hL₀.le x) = |k l (projIcc 0 L₀ hL₀.le x)| :=
        (abs_of_pos (hk_pos l _ hl)).symm
      rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hsum]
      nth_rw 1 [hkl]
      rw [← Finset.mul_sum]; ring
    · simp only [hl, ↓reduceIte] at hTl; rw [hTl, map_neg]
      filter_upwards [Lp.coeFn_neg (edgeDerivL2 L₀ (ψ.val l))] with x hneg
      have hkl : k l (projIcc 0 L₀ hL₀.le x) = -|k l (projIcc 0 L₀ hL₀.le x)| := by
        rw [abs_of_neg (hk_neg l _ (not_lt.mp hl)), neg_neg]
      rw [hneg, Pi.neg_apply]; nth_rw 1 [hkl]; ring
  filter_upwards [ae_all_iff.mpr hae_T2] with x hx
  have hrew := Finset.sum_congr (s₁ := Finset.univ) rfl fun l _ ↦ hx l
  have hpos_eq : (∑ l ∈ Spos, if l.val < D then
        |k l (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val l) x ^ 2 -
          (2 / ((N : ℝ) - (D : ℝ))) * ∑ j ∈ Sneg, |k l (projIcc 0 L₀ hL₀.le x)| *
            edgeDerivL2 L₀ (ψ.val l) x * edgeDerivL2 L₀ (ψ.val j) x
      else |k l (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val l) x ^ 2) =
      (∑ l ∈ Spos, |k l (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val l) x ^ 2) -
        (2 / ((N : ℝ) - (D : ℝ))) * ∑ l ∈ Spos, ∑ j ∈ Sneg,
          |k l (projIcc 0 L₀ hL₀.le x)| *
            edgeDerivL2 L₀ (ψ.val l) x * edgeDerivL2 L₀ (ψ.val j) x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l hl ↦ by simp [(Finset.mem_filter.mp hl).2]
  have hneg_eq : (∑ l ∈ Sneg, if l.val < D then
        |k l (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val l) x ^ 2 -
          (2 / ((N : ℝ) - (D : ℝ))) * ∑ j ∈ Sneg, |k l (projIcc 0 L₀ hL₀.le x)| *
            edgeDerivL2 L₀ (ψ.val l) x * edgeDerivL2 L₀ (ψ.val j) x
      else |k l (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val l) x ^ 2) =
      ∑ l ∈ Sneg, |k l (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val l) x ^ 2 :=
    Finset.sum_congr rfl fun l hl ↦ by simp [not_lt.mpr (Finset.mem_filter.mp hl).2]
  have hsum_eq : (∑ l : Fin N, k l (projIcc 0 L₀ hL₀.le x) *
        edgeDerivL2 L₀ (ψ.val l) x * edgeDerivL2 L₀ ((starT2Equiv hD hDN hL₀ ψ).val l) x) =
      (∑ i : Fin N, |k i (projIcc 0 L₀ hL₀.le x)| * edgeDerivL2 L₀ (ψ.val i) x ^ 2) -
        (2 / (Sneg.card : ℝ)) * ∑ l ∈ Spos, ∑ j ∈ Sneg,
          |k l (projIcc 0 L₀ hL₀.le x)| *
            edgeDerivL2 L₀ (ψ.val l) x * edgeDerivL2 L₀ (ψ.val j) x := by
    rw [hrew, ← starPosEdges_union_starNegEdges N D,
      Finset.sum_union (disjoint_starPosEdges_starNegEdges N D),
      Finset.sum_union (disjoint_starPosEdges_starNegEdges N D), cast_card_starNegEdges hDN,
      hpos_eq, hneg_eq]
    ring
  rw [hsum_eq]
  exact hquad (fun i ↦ |k i (projIcc 0 L₀ hL₀.le x)|)
    (fun i ↦ edgeDerivL2 L₀ (ψ.val i) x) (fun i ↦ hk_bounds i _)

private theorem exists_tCoercive_starDirichletForm_equilateral {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L₀ : ℝ} (hL₀ : 0 < L₀) {k : Fin N → C(Icc 0 L₀, ℝ)} {I_bound S_bound : Fin N → ℝ}
    (hI_pos : ∀ j, 0 < I_bound j) (hk_pos : ∀ j (x : Icc 0 L₀), j.val < D → 0 < k j x)
    (hk_neg : ∀ j (x : Icc 0 L₀), D ≤ j.val → k j x < 0)
    (hk_bounds : ∀ j (x : Icc 0 L₀), I_bound j ≤ |k j x| ∧ |k j x| ≤ S_bound j)
    (h_cond :
      ({l : Fin N | D ≤ l.val} : Finset (Fin N)).sup' (starNegEdges_nonempty hDN) S_bound *
          ∑ l ∈ ({l : Fin N | l.val < D} : Finset (Fin N)), (1 / I_bound l) <
        (D : ℝ) ^ 2 / ((N : ℝ) - (D : ℝ)) ∨
      ({l : Fin N | l.val < D} : Finset (Fin N)).sup' (starPosEdges_nonempty hD hDN) S_bound *
          ∑ l ∈ ({l : Fin N | D ≤ l.val} : Finset (Fin N)), (1 / I_bound l) <
        ((N : ℝ) - (D : ℝ)) ^ 2 / (D : ℝ)) :
    ∃ T' : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) ≃L[ℝ]
        StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀),
      ∃ c > 0, ∀ ψ, c * ‖ψ‖ ^ 2 ≤
        starDirichletForm (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) k ψ (T' ψ) :=
  h_cond.elim
    (exists_tCoercive_starDirichletForm_equilateral_case1
      hD hDN hL₀ hI_pos hk_pos hk_neg hk_bounds)
    (exists_tCoercive_starDirichletForm_equilateral_case2
      hD hDN hL₀ hI_pos hk_pos hk_neg hk_bounds)

/-- **Theorem 2.3 (`\label{th_star_N_more}`, Equilateral Multiphase Dirichlet Star
Well-Posedness)**: under the sign and spectral separation bounds on an equilateral star network
(`0 < L₀`) with `1 ≤ D < N`, every source functional `f ∈ H⁻¹(𝒮)` admits a unique weak solution
`ψ ∈ H¹₀(𝒮)`. -/
theorem existsUnique_starDirichlet_multiphase_equilateral {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L₀ : ℝ} (hL₀ : 0 < L₀) {k : Fin N → C(Icc 0 L₀, ℝ)} {I_bound S_bound : Fin N → ℝ}
    (hI_pos : ∀ j, 0 < I_bound j) (hk_pos : ∀ j (x : Icc 0 L₀), j.val < D → 0 < k j x)
    (hk_neg : ∀ j (x : Icc 0 L₀), D ≤ j.val → k j x < 0)
    (hk_bounds : ∀ j (x : Icc 0 L₀), I_bound j ≤ |k j x| ∧ |k j x| ≤ S_bound j)
    (h_cond :
      ({l : Fin N | D ≤ l.val} : Finset (Fin N)).sup' (starNegEdges_nonempty hDN) S_bound *
          ∑ l ∈ ({l : Fin N | l.val < D} : Finset (Fin N)), (1 / I_bound l) <
        (D : ℝ) ^ 2 / ((N : ℝ) - (D : ℝ)) ∨
      ({l : Fin N | l.val < D} : Finset (Fin N)).sup' (starPosEdges_nonempty hD hDN) S_bound *
          ∑ l ∈ ({l : Fin N | D ≤ l.val} : Finset (Fin N)), (1 / I_bound l) <
        ((N : ℝ) - (D : ℝ)) ^ 2 / (D : ℝ))
    (f : StarHMinus1 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀)) :
    ∃! ψ : StarH10 (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀),
      IsStarDirichletWeakSolution (fun _ : Fin N ↦ L₀) (fun _ ↦ hL₀) k f ψ := by
  obtain ⟨T', c, hc, hle⟩ := exists_tCoercive_starDirichletForm_equilateral hD hDN hL₀
    hI_pos hk_pos hk_neg hk_bounds h_cond
  simp_rw [isStarDirichletWeakSolution_iff]
  exact (IsTCoercive.of_apply_right T' hc hle).existsUnique_forall_eq f

/-! ### Corollary 2.4: General unequal-length multiphase networks -/

/-- **$T$-Coercivity for General Multiphase Star Networks (Continuous Conductivities)**: on an
`N`-edge star network with arbitrary positive edge lengths `L` and continuous conductivities `k`
satisfying sign and two-sided modulus bounds `I_bound j ≤ |k j x| ≤ S_bound j`, either length-scaled
dominance inequality implies that `starDirichletForm L hL k` is $T$-coercive. -/
theorem isTCoercive_starDirichletForm_multiphase {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) {k : ∀ j, C(Icc 0 (L j), ℝ)}
    {I_bound S_bound : Fin N → ℝ} (hI_pos : ∀ j, 0 < I_bound j)
    (hk_pos : ∀ j (x : Icc 0 (L j)), j.val < D → 0 < k j x)
    (hk_neg : ∀ j (x : Icc 0 (L j)), D ≤ j.val → k j x < 0)
    (hk_bounds : ∀ j (x : Icc 0 (L j)), I_bound j ≤ |k j x| ∧ |k j x| ≤ S_bound j)
    (h_cond :
      ({l : Fin N | D ≤ l.val} : Finset (Fin N)).sup' (starNegEdges_nonempty hDN)
          (fun l ↦ S_bound l / L l) *
          ∑ l ∈ ({l : Fin N | l.val < D} : Finset (Fin N)), (L l / I_bound l) <
        (D : ℝ) ^ 2 / ((N : ℝ) - (D : ℝ)) ∨
      ({l : Fin N | l.val < D} : Finset (Fin N)).sup' (starPosEdges_nonempty hD hDN)
          (fun l ↦ S_bound l / L l) *
          ∑ l ∈ ({l : Fin N | D ≤ l.val} : Finset (Fin N)), (L l / I_bound l) <
        ((N : ℝ) - (D : ℝ)) ^ 2 / (D : ℝ)) :
    IsTCoercive (starDirichletForm L hL k) := by
  refine isTCoercive_of_comp_equiv_exists (starRescaleH10 hL)
    (starDirichletForm_eq_unit_rescale hL k) ?_
  refine exists_tCoercive_starDirichletForm_equilateral hD hDN zero_lt_one
    (I_bound := fun j ↦ I_bound j / L j) (S_bound := fun j ↦ S_bound j / L j)
    (fun j ↦ div_pos (hI_pos j) (hL j))
    (fun j y hj ↦ by rw [edgeRescaleConductivity_apply]; exact div_pos (hk_pos j _ hj) (hL j))
    (fun j y hj ↦ by
      rw [edgeRescaleConductivity_apply]; exact div_neg_of_neg_of_pos (hk_neg j _ hj) (hL j))
    (fun j y ↦ by
      rw [edgeRescaleConductivity_apply, abs_div, abs_of_pos (hL j)]
      have hb := hk_bounds j ⟨L j * y.val,
        ⟨mul_nonneg (hL j).le y.2.1, mul_le_of_le_one_right (hL j).le y.2.2⟩⟩
      exact ⟨div_le_div_of_nonneg_right hb.1 (hL j).le, div_le_div_of_nonneg_right hb.2 (hL j).le⟩)
    (by simpa only [one_div_div] using h_cond)

/-- **Equilateral Multiphase $T$-Coercivity**: on an `N`-edge star network with `L j = L₀ > 0`,
`1 ≤ D < N`, and continuous conductivities `k` positive on `{j | j.val < D}` and negative on
`{j | D ≤ j.val}` satisfying `I_bound j ≤ |k j x| ≤ S_bound j`, either dominance bound implies
that `starDirichletForm L hL k` is $T$-coercive. -/
theorem isTCoercive_starDirichletForm_equilateral {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hL_eq : ∀ j : Fin N, L j = L₀) {k : ∀ j, C(Icc 0 (L j), ℝ)}
    {I_bound S_bound : Fin N → ℝ} (hI_pos : ∀ j, 0 < I_bound j)
    (hk_pos : ∀ j (x : Icc 0 (L j)), j.val < D → 0 < k j x)
    (hk_neg : ∀ j (x : Icc 0 (L j)), D ≤ j.val → k j x < 0)
    (hk_bounds : ∀ j (x : Icc 0 (L j)), I_bound j ≤ |k j x| ∧ |k j x| ≤ S_bound j)
    (h_cond :
      ({l : Fin N | D ≤ l.val} : Finset (Fin N)).sup' (starNegEdges_nonempty hDN) S_bound *
          ∑ l ∈ ({l : Fin N | l.val < D} : Finset (Fin N)), (1 / I_bound l) <
        (D : ℝ) ^ 2 / ((N : ℝ) - (D : ℝ)) ∨
      ({l : Fin N | l.val < D} : Finset (Fin N)).sup' (starPosEdges_nonempty hD hDN) S_bound *
          ∑ l ∈ ({l : Fin N | D ≤ l.val} : Finset (Fin N)), (1 / I_bound l) <
        ((N : ℝ) - (D : ℝ)) ^ 2 / (D : ℝ)) :
    IsTCoercive (starDirichletForm L hL k) := by
  refine isTCoercive_starDirichletForm_multiphase hD hDN hL hI_pos hk_pos hk_neg hk_bounds ?_
  have hL0' : L₀ ≠ 0 := hL₀.ne'
  let Sneg : Finset (Fin N) := {l : Fin N | D ≤ l.val}
  let Spos : Finset (Fin N) := {l : Fin N | l.val < D}
  rcases h_cond with h1 | h2
  · left
    have hsup : Sneg.sup' (starNegEdges_nonempty hDN) (fun l ↦ S_bound l / L l) =
        Sneg.sup' (starNegEdges_nonempty hDN) S_bound / L₀ := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun l hl ↦ ?_
        rw [hL_eq l]; exact div_le_div_of_nonneg_right (Finset.le_sup' S_bound hl) hL₀.le
      · obtain ⟨l₀, hl₀, hmax⟩ := Finset.exists_mem_eq_sup' (starNegEdges_nonempty hDN) S_bound
        rw [hmax, ← hL_eq l₀]
        exact Finset.le_sup' (fun l ↦ S_bound l / L l) hl₀
    have hsum : (∑ l ∈ Spos, (L l / I_bound l)) = L₀ * ∑ l ∈ Spos, (1 / I_bound l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hL_eq l, mul_one_div]
    rw [hsup, hsum]
    calc (Sneg.sup' (starNegEdges_nonempty hDN) S_bound / L₀) *
          (L₀ * ∑ l ∈ Spos, (1 / I_bound l))
        = Sneg.sup' (starNegEdges_nonempty hDN) S_bound * ∑ l ∈ Spos, (1 / I_bound l) := by
            field_simp [hL0']
      _ < (D : ℝ) ^ 2 / ((N : ℝ) - (D : ℝ)) := h1
  · right
    have hsup : Spos.sup' (starPosEdges_nonempty hD hDN) (fun l ↦ S_bound l / L l) =
        Spos.sup' (starPosEdges_nonempty hD hDN) S_bound / L₀ := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun l hl ↦ ?_
        rw [hL_eq l]; exact div_le_div_of_nonneg_right (Finset.le_sup' S_bound hl) hL₀.le
      · obtain ⟨l₀, hl₀, hmax⟩ := Finset.exists_mem_eq_sup' (starPosEdges_nonempty hD hDN) S_bound
        rw [hmax, ← hL_eq l₀]
        exact Finset.le_sup' (fun l ↦ S_bound l / L l) hl₀
    have hsum : (∑ l ∈ Sneg, (L l / I_bound l)) = L₀ * ∑ l ∈ Sneg, (1 / I_bound l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hL_eq l, mul_one_div]
    rw [hsup, hsum]
    calc (Spos.sup' (starPosEdges_nonempty hD hDN) S_bound / L₀) *
          (L₀ * ∑ l ∈ Sneg, (1 / I_bound l))
        = Spos.sup' (starPosEdges_nonempty hD hDN) S_bound * ∑ l ∈ Sneg, (1 / I_bound l) := by
            field_simp [hL0']
      _ < ((N : ℝ) - (D : ℝ)) ^ 2 / (D : ℝ) := h2

/-- **General Multiphase Dirichlet Star-Graph Well-Posedness (Continuous Conductivities)**: under
the length-scaled dominance condition on `I_bound` and `S_bound`, every `f ∈ H⁻¹(𝒮)` admits a
unique weak solution `ψ ∈ H¹₀(𝒮)`. -/
theorem existsUnique_starDirichlet_multiphase {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) {k : ∀ j, C(Icc 0 (L j), ℝ)}
    {I_bound S_bound : Fin N → ℝ} (hI_pos : ∀ j, 0 < I_bound j)
    (hk_pos : ∀ j (x : Icc 0 (L j)), j.val < D → 0 < k j x)
    (hk_neg : ∀ j (x : Icc 0 (L j)), D ≤ j.val → k j x < 0)
    (hk_bounds : ∀ j (x : Icc 0 (L j)), I_bound j ≤ |k j x| ∧ |k j x| ≤ S_bound j)
    (h_cond :
      ({l : Fin N | D ≤ l.val} : Finset (Fin N)).sup' (starNegEdges_nonempty hDN)
          (fun l ↦ S_bound l / L l) *
          ∑ l ∈ ({l : Fin N | l.val < D} : Finset (Fin N)), (L l / I_bound l) <
        (D : ℝ) ^ 2 / ((N : ℝ) - (D : ℝ)) ∨
      ({l : Fin N | l.val < D} : Finset (Fin N)).sup' (starPosEdges_nonempty hD hDN)
          (fun l ↦ S_bound l / L l) *
          ∑ l ∈ ({l : Fin N | D ≤ l.val} : Finset (Fin N)), (L l / I_bound l) <
        ((N : ℝ) - (D : ℝ)) ^ 2 / (D : ℝ))
    (f : StarHMinus1 L hL) :
    ∃! ψ : StarH10 L hL, IsStarDirichletWeakSolution L hL k f ψ := by
  simp_rw [isStarDirichletWeakSolution_iff]
  exact (isTCoercive_starDirichletForm_multiphase hD hDN hL hI_pos hk_pos hk_neg
    hk_bounds h_cond).existsUnique_forall_eq f

/-- **$T$-Coercivity for General Multiphase Star Networks ($\widehat{H}^1$ Conductivities)**:
specialization of `isTCoercive_starDirichletForm_multiphase` to broken Sobolev conductivities
`k : StarH1Hat L` via their continuous representatives `fun j ↦ edgeRepC0 (hL j) (k j)`. -/
theorem isTCoercive_starDirichletForm_multiphase_h1 {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) {k : StarH1Hat L}
    {I_bound S_bound : Fin N → ℝ} (hI_pos : ∀ j, 0 < I_bound j)
    (hk_pos : ∀ j (x : Icc 0 (L j)), j.val < D → 0 < edgeRepC0 (hL j) (k j) x)
    (hk_neg : ∀ j (x : Icc 0 (L j)), D ≤ j.val → edgeRepC0 (hL j) (k j) x < 0)
    (hk_bounds : ∀ j (x : Icc 0 (L j)),
      I_bound j ≤ |edgeRepC0 (hL j) (k j) x| ∧ |edgeRepC0 (hL j) (k j) x| ≤ S_bound j)
    (h_cond :
      ({l : Fin N | D ≤ l.val} : Finset (Fin N)).sup' (starNegEdges_nonempty hDN)
          (fun l ↦ S_bound l / L l) *
          ∑ l ∈ ({l : Fin N | l.val < D} : Finset (Fin N)), (L l / I_bound l) <
        (D : ℝ) ^ 2 / ((N : ℝ) - (D : ℝ)) ∨
      ({l : Fin N | l.val < D} : Finset (Fin N)).sup' (starPosEdges_nonempty hD hDN)
          (fun l ↦ S_bound l / L l) *
          ∑ l ∈ ({l : Fin N | D ≤ l.val} : Finset (Fin N)), (L l / I_bound l) <
        ((N : ℝ) - (D : ℝ)) ^ 2 / (D : ℝ)) :
    IsTCoercive (starDirichletForm L hL (fun j ↦ edgeRepC0 (hL j) (k j))) :=
  isTCoercive_starDirichletForm_multiphase hD hDN hL hI_pos hk_pos hk_neg hk_bounds h_cond

/-- **Corollary 2.4 (`\label{coro_star_N_more}`, General Multiphase $\widehat{H}^1$
Well-Posedness)**: for broken Sobolev conductivities `k ∈ Ĥ¹(𝒮)` whose continuous edge
representatives are positive on `{j | j.val < D}`, negative on `{j | D ≤ j.val}`, bounded in
modulus between `I_bound` and `S_bound`, and satisfy either length-scaled dominance bound, every
`f ∈ H⁻¹(𝒮)` admits a unique weak solution `ψ ∈ H¹₀(𝒮)`. -/
theorem existsUnique_starDirichlet_multiphase_h1 {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) {k : StarH1Hat L}
    {I_bound S_bound : Fin N → ℝ} (hI_pos : ∀ j, 0 < I_bound j)
    (hk_pos : ∀ j (x : Icc 0 (L j)), j.val < D → 0 < edgeRepC0 (hL j) (k j) x)
    (hk_neg : ∀ j (x : Icc 0 (L j)), D ≤ j.val → edgeRepC0 (hL j) (k j) x < 0)
    (hk_bounds : ∀ j (x : Icc 0 (L j)),
      I_bound j ≤ |edgeRepC0 (hL j) (k j) x| ∧ |edgeRepC0 (hL j) (k j) x| ≤ S_bound j)
    (h_cond :
      ({l : Fin N | D ≤ l.val} : Finset (Fin N)).sup' (starNegEdges_nonempty hDN)
          (fun l ↦ S_bound l / L l) *
          ∑ l ∈ ({l : Fin N | l.val < D} : Finset (Fin N)), (L l / I_bound l) <
        (D : ℝ) ^ 2 / ((N : ℝ) - (D : ℝ)) ∨
      ({l : Fin N | l.val < D} : Finset (Fin N)).sup' (starPosEdges_nonempty hD hDN)
          (fun l ↦ S_bound l / L l) *
          ∑ l ∈ ({l : Fin N | D ≤ l.val} : Finset (Fin N)), (L l / I_bound l) <
        ((N : ℝ) - (D : ℝ)) ^ 2 / (D : ℝ))
    (f : StarHMinus1 L hL) :
    ∃! ψ : StarH10 L hL,
      IsStarDirichletWeakSolution L hL (fun j ↦ edgeRepC0 (hL j) (k j)) f ψ :=
  existsUnique_starDirichlet_multiphase hD hDN hL hI_pos hk_pos hk_neg hk_bounds h_cond f

/-! ### Concrete non-constant $\widehat{H}^1$ multiphase witness (`N = 3, D = 2`) -/

/-- Positivity of every edge length in the inhomogeneous 3-edge profile `![1, 2, 1]`. -/
theorem threeEdgeWitnessLengths_pos (j : Fin 3) : 0 < (![1, 2, 1] : Fin 3 → ℝ) j := by
  fin_cases j <;> simp

/-- Non-constant broken Sobolev conductivity `k : StarH1Hat ![1, 2, 1]` with affine edge profiles
`2 + x` on `e₀`, `3 + x / 2` on `e₁`, and `-(1 / 4 + x / 8)` on `e₂`. -/
def threeEdgeWitnessConductivity : StarH1Hat (![1, 2, 1] : Fin 3 → ℝ) :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    match j with
    | 0 => TauCeti.W1p.const 2 + TauCeti.W1p.intervalCoord
    | 1 => TauCeti.W1p.const 3 + (1 / 2 : ℝ) • TauCeti.W1p.intervalCoord
    | 2 => -(TauCeti.W1p.const (1 / 4) + (1 / 8 : ℝ) • TauCeti.W1p.intervalCoord)

/-- Lower modulus bounds `![2, 3, 1 / 4]` for `threeEdgeWitnessConductivity`. -/
def threeEdgeWitnessLowerBound : Fin 3 → ℝ := ![2, 3, 1 / 4]

/-- Upper modulus bounds `![3, 4, 3 / 8]` for `threeEdgeWitnessConductivity`. -/
def threeEdgeWitnessUpperBound : Fin 3 → ℝ := ![3, 4, 3 / 8]

private theorem threeEdgeWitnessConductivity_rep_zero
    (x : Icc (0 : ℝ) ((![1, 2, 1] : Fin 3 → ℝ) 0)) :
    edgeRepC0 (threeEdgeWitnessLengths_pos 0) (threeEdgeWitnessConductivity 0) x = 2 + x.val := by
  change edgeRepC0 _ (TauCeti.W1p.const 2 + TauCeti.W1p.intervalCoord) x = _
  rw [map_add, ContinuousMap.add_apply, edgeRepC0_const, ContinuousMap.const_apply,
    edgeRepC0_intervalCoord]

private theorem threeEdgeWitnessConductivity_rep_one
    (x : Icc (0 : ℝ) ((![1, 2, 1] : Fin 3 → ℝ) 1)) :
    edgeRepC0 (threeEdgeWitnessLengths_pos 1) (threeEdgeWitnessConductivity 1) x =
      3 + x.val / 2 := by
  change edgeRepC0 _ (TauCeti.W1p.const 3 + (1 / 2 : ℝ) • TauCeti.W1p.intervalCoord) x = _
  rw [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, edgeRepC0_const,
    ContinuousMap.const_apply, edgeRepC0_intervalCoord, smul_eq_mul]
  ring

private theorem threeEdgeWitnessConductivity_rep_two
    (x : Icc (0 : ℝ) ((![1, 2, 1] : Fin 3 → ℝ) 2)) :
    edgeRepC0 (threeEdgeWitnessLengths_pos 2) (threeEdgeWitnessConductivity 2) x =
      -(1 / 4 + x.val / 8) := by
  change edgeRepC0 _ (-(TauCeti.W1p.const (1 / 4) + (1 / 8 : ℝ) • TauCeti.W1p.intervalCoord)) x = _
  rw [map_neg, map_add, map_smul, ContinuousMap.neg_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, edgeRepC0_const, ContinuousMap.const_apply, edgeRepC0_intervalCoord,
    smul_eq_mul]
  ring

private theorem forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ j : Fin 3, P j
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

/-- Every component of `threeEdgeWitnessConductivity` is genuinely non-constant on its edge. -/
theorem threeEdgeWitnessConductivity_trace0_ne_traceL (j : Fin 3) :
    edgeTrace0 (threeEdgeWitnessLengths_pos j) (threeEdgeWitnessConductivity j) ≠
      edgeTraceL (threeEdgeWitnessLengths_pos j) (threeEdgeWitnessConductivity j) := by
  revert j; refine forall_fin_three ?_ ?_ ?_
  · rw [edgeTrace0_eq_edgeRepC0, edgeTraceL_eq_edgeRepC0,
      threeEdgeWitnessConductivity_rep_zero, threeEdgeWitnessConductivity_rep_zero]; simp
  · rw [edgeTrace0_eq_edgeRepC0, edgeTraceL_eq_edgeRepC0,
      threeEdgeWitnessConductivity_rep_one, threeEdgeWitnessConductivity_rep_one]; simp
  · rw [edgeTrace0_eq_edgeRepC0, edgeTraceL_eq_edgeRepC0,
      threeEdgeWitnessConductivity_rep_two, threeEdgeWitnessConductivity_rep_two]; simp

/-- All hypotheses of `existsUnique_starDirichlet_multiphase_h1` hold simultaneously for
`threeEdgeWitnessConductivity : StarH1Hat ![1, 2, 1]` (`N = 3, D = 2`), yielding unique weak
solvability for every `f ∈ H⁻¹(𝒮)`. -/
theorem existsUnique_starDirichlet_threeEdgeWitness
    (f : StarHMinus1 (![1, 2, 1] : Fin 3 → ℝ) threeEdgeWitnessLengths_pos) :
    ∃! ψ : StarH10 (![1, 2, 1] : Fin 3 → ℝ) threeEdgeWitnessLengths_pos,
      IsStarDirichletWeakSolution (![1, 2, 1] : Fin 3 → ℝ) threeEdgeWitnessLengths_pos
        (fun j ↦ edgeRepC0 (threeEdgeWitnessLengths_pos j) (threeEdgeWitnessConductivity j))
        f ψ := by
  refine existsUnique_starDirichlet_multiphase_h1 (N := 3) (D := 2) (by omega) (by omega)
    threeEdgeWitnessLengths_pos (k := threeEdgeWitnessConductivity)
    (I_bound := threeEdgeWitnessLowerBound) (S_bound := threeEdgeWitnessUpperBound)
    (forall_fin_three (by simp [threeEdgeWitnessLowerBound])
      (by simp [threeEdgeWitnessLowerBound]) (by simp [threeEdgeWitnessLowerBound]))
    (forall_fin_three
      (fun x _ ↦ by rw [threeEdgeWitnessConductivity_rep_zero]; linarith [x.2.1])
      (fun x _ ↦ by rw [threeEdgeWitnessConductivity_rep_one]; linarith [x.2.1])
      (fun _ hj ↦ by simp at hj))
    (forall_fin_three (fun _ hj ↦ by simp at hj) (fun _ hj ↦ by simp at hj)
      (fun x _ ↦ by rw [threeEdgeWitnessConductivity_rep_two]; linarith [x.2.1]))
    (forall_fin_three
      (fun x ↦ by
        have hx0 := x.2.1; have hx1 : x.val ≤ 1 := x.2.2
        rw [threeEdgeWitnessConductivity_rep_zero, abs_of_pos (by linarith)]
        simp only [threeEdgeWitnessLowerBound, threeEdgeWitnessUpperBound, Matrix.cons_val_zero]
        constructor <;> linarith)
      (fun x ↦ by
        have hx0 := x.2.1; have hx2 : x.val ≤ 2 := x.2.2
        rw [threeEdgeWitnessConductivity_rep_one, abs_of_pos (by linarith)]
        simp only [threeEdgeWitnessLowerBound, threeEdgeWitnessUpperBound, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        constructor <;> linarith)
      (fun x ↦ by
        have hx0 := x.2.1; have hx1 : x.val ≤ 1 := x.2.2
        rw [threeEdgeWitnessConductivity_rep_two, abs_neg, abs_of_pos (by linarith)]
        simp only [threeEdgeWitnessLowerBound, threeEdgeWitnessUpperBound, Matrix.cons_val]
        constructor <;> linarith))
    (Or.inl ?_) f
  have hneg_set : ({l : Fin 3 | 2 ≤ l.val} : Finset (Fin 3)) = {2} := by
    ext l; fin_cases l <;> simp
  have hpos_set : ({l : Fin 3 | l.val < 2} : Finset (Fin 3)) = {0, 1} := by
    ext l; fin_cases l <;> simp
  have hsup := finset_sup'_const ({l : Fin 3 | 2 ≤ l.val} : Finset (Fin 3))
    (starNegEdges_nonempty (by omega))
    (fun l ↦ threeEdgeWitnessUpperBound l / (![1, 2, 1] : Fin 3 → ℝ) l) (c := 3 / 8)
    fun l hl ↦ by
      rw [hneg_set, Finset.mem_singleton] at hl; subst hl
      simp [threeEdgeWitnessUpperBound]
  rw [hsup, hpos_set]; simp [threeEdgeWitnessLowerBound]; norm_num

end Papers.arxiv_2407_06661
