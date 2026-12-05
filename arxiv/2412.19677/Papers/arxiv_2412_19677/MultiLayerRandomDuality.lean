module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19677.MultiLayerCoords
public import Papers.arxiv_2412_19677.SubspaceInjectivity
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Multi-Layer Random Duality Comparison, Concentration, and Typical Injectivity

Formalizes the compact domain setup, `(d + 2)`-layer continuum Gordon expectation and lower-tail
comparison inequalities, `O(1 / √n)` Gaussian Lipschitz concentration, proportional-regime
operator-norm ball coercion, random dual injectivity transfer (`fRdMultiBall` → `fRpMulti` →
`IsTypicallyInjectiveByMode`), and canonical recursive ball radii for `(d + 2)`-layer ReLU
networks from Mihailo Stojnic, *"Deep ReLU networks -- injectivity capacity upper bounds"*,
`arXiv:2412.19677v1` (Section 3.2).
-/

namespace Papers.arxiv_2412_19677

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix

/-! ### Part 1: Compact Multi-Layer Domains and Flat Gordon Identities -/

public section

/-- Ball-regularized outer feasible domain for `(d + 2)`-layer primal/dual minimax programs. -/
def outerSetMulti (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ) : Set ((j : Fin (d + 3)) → Fin (dims j) → ℝ) :=
  {s | euclNorm (s 0) = 1 ∧
    (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
    fInj mode (dims 0) (s (Fin.last (d + 2))) < 0}

/-- Membership characterization for `outerSetMulti`. -/
theorem mem_outerSetMulti_iff (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ) (s : (j : Fin (d + 3)) → Fin (dims j) → ℝ) :
    s ∈ outerSetMulti mode R dims ↔
      euclNorm (s 0) = 1 ∧
        (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
        fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 := by
  rw [outerSetMulti]; rfl

/-- Spherical inner feasible domain for `(d + 2)`-layer primal/dual minimax programs. -/
def innerSetMulti {d : ℕ} (dims : Fin (d + 3) → ℕ) :
    Set ((l : Fin (d + 2)) → Fin (dims l.succ) → ℝ) :=
  {y | ∀ l : Fin (d + 2), euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val}

/-- Membership characterization for `innerSetMulti`. -/
theorem mem_innerSetMulti_iff {d : ℕ} (dims : Fin (d + 3) → ℕ)
    (y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ) :
    y ∈ innerSetMulti dims ↔
      ∀ l : Fin (d + 2), euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val := by
  rw [innerSetMulti]; rfl

/-- `outerSetMulti` is compact and nonempty whenever `R ≥ 0` and all dimensions are positive. -/
theorem outerMulti_compact_nonempty (mode : InjectivityMode) {d : ℕ} {R : Fin (d + 2) → ℝ}
    (hR : ∀ j, 0 ≤ R j) (dims : Fin (d + 3) → ℕ) [∀ j, NeZero (dims j)] :
    CompactSpace ↥(outerSetMulti mode R dims) ∧ Nonempty ↥(outerSetMulti mode R dims) := by
  let K : (j : Fin (d + 3)) → Set (Fin (dims j) → ℝ) :=
    Fin.cases (motive := fun j : Fin (d + 3) ↦ Set (Fin (dims j) → ℝ))
      {x | euclNorm x = 1} (fun k ↦ {z | euclNorm z ≤ R k * √(dims 0 : ℝ) ^ (k.val + 1)})
  have heq : outerSetMulti mode R dims =
      Set.univ.pi K ∩ (fun s ↦ s (Fin.last (d + 2))) ⁻¹' {t | fInj mode (dims 0) t < 0} := by
    ext s; rw [mem_outerSetMulti_iff]
    simp only [Set.mem_inter_iff, Set.mem_univ_pi, Fin.forall_fin_succ, K, Fin.cases_zero,
      Fin.cases_succ, Set.mem_preimage, Set.mem_ofPred_eq, and_assoc]
  let s₀ : (j : Fin (d + 3)) → Fin (dims j) → ℝ :=
    Fin.cases (motive := fun j : Fin (d + 3) ↦ Fin (dims j) → ℝ)
      ((1 : ℝ) • Pi.single 0 1) (fun _ ↦ 0)
  refine ⟨isCompact_iff_compactSpace.mp (heq ▸ (isCompact_univ_pi fun j ↦
    Fin.cases (isCompact_euclNorm_eq (dims 0) 1) (fun k ↦ isCompact_euclNorm_le _ _) j).inter_right
    ((isClosed_setOf_fInj_lt_zero mode _ _).preimage (continuous_apply _))),
    ⟨s₀, (mem_outerSetMulti_iff _ _ _ _).mpr ⟨euclNorm_single_eq zero_le_one,
      fun j ↦ by simp [s₀, mul_nonneg (hR j) (pow_nonneg (Real.sqrt_nonneg _) _)],
      by change fInj mode (dims 0) (s₀ (Fin.last (d + 1)).succ) < 0
         simp only [s₀, Fin.cases_succ]
         exact fInj_zero_lt_zero mode (dims 0) (dims (Fin.last (d + 1)).succ)⟩⟩⟩

/-- `innerSetMulti` is compact and nonempty whenever output dimensions are positive. -/
theorem innerMulti_compact_nonempty {d : ℕ} (dims : Fin (d + 3) → ℕ)
    [∀ l : Fin (d + 2), NeZero (dims l.succ)] :
    CompactSpace ↥(innerSetMulti dims) ∧ Nonempty ↥(innerSetMulti dims) := by
  have heq : innerSetMulti dims = Set.univ.pi fun l : Fin (d + 2) ↦
      {y : Fin (dims l.succ) → ℝ | euclNorm y = ((√(dims 0 : ℝ))⁻¹) ^ l.val} := by
    ext y; simp only [mem_innerSetMulti_iff, Set.mem_univ_pi, Set.mem_ofPred_eq]
  exact ⟨isCompact_iff_compactSpace.mp (heq ▸ isCompact_univ_pi fun l ↦ isCompact_euclNorm_eq _ _),
    ⟨fun l ↦ (((√(dims 0 : ℝ))⁻¹) ^ l.val) • Pi.single (0 : Fin (dims l.succ)) (1 : ℝ),
      (mem_innerSetMulti_iff dims _).mpr fun l ↦ euclNorm_single_eq (by positivity)⟩⟩

end

private def layerIn {d : ℕ} {dims : Fin (d + 3) → ℕ}
    (s : (j : Fin (d + 3)) → Fin (dims j) → ℝ) (l : Fin (d + 2)) : Fin (dims l.castSucc) → ℝ :=
  if l.val = 0 then s l.castSucc else reluVec (s l.castSucc)

private noncomputable def layerScale (n : ℕ) {d : ℕ} (l : Fin (d + 2)) : ℝ :=
  ((√(n : ℝ))⁻¹) ^ l.val

private lemma euclNorm_layerIn_eq {d : ℕ} {dims : Fin (d + 3) → ℕ}
    {s : (j : Fin (d + 3)) → Fin (dims j) → ℝ} (hs0 : euclNorm (s 0) = 1) (l : Fin (d + 2)) :
    euclNorm (layerIn s l) = if l.val = 0 then 1 else euclNorm (reluVec (s l.castSucc)) := by
  by_cases hl : l.val = 0
  · obtain rfl : l = 0 := Fin.ext hl; simpa [layerIn] using hs0
  · simp [layerIn, hl]

public section

/-- Flat-coordinate decomposition of `phiRpMulti (primalMultiOfFlat g)`. -/
theorem phiRpMulti_primalMultiOfFlat_eq {d : ℕ} {dims : Fin (d + 3) → ℕ}
    (s : (j : Fin (d + 3)) → Fin (dims j) → ℝ)
    (y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ) (g : PrimalMultiIdx dims → ℝ) :
    phiRpMulti dims (primalMultiOfFlat g) s y =
      (∑ a : PrimalMultiIdx dims,
        layerReluPrimalCoeff
          (if a.1.val = 0 then s a.1.castSucc else reluVec (s a.1.castSucc))
          (y a.1) a.2 * g a) +
      -(∑ l : Fin (d + 2), ∑ i : Fin (dims l.succ), y l i * s l.succ i) := by
  rw [phiRpMulti_def]; simp_rw [mul_sub, Finset.sum_sub_distrib]
  conv_rhs => rw [Fintype.sum_sigma]
  have hterm (l : Fin (d + 2)) :
      (∑ i : Fin (dims l.succ), y l i * (primalMultiOfFlat g l).mulVec (layerIn s l) i) =
        ∑ ia : Fin (dims l.succ) × Fin (dims l.castSucc),
          layerReluPrimalCoeff (layerIn s l) (y l) ia * g ⟨l, ia⟩ := by
    rw [matrix_inner_eq_sum_prod]
    exact Finset.sum_congr rfl fun ia _ ↦ by
      simp only [primalMultiOfFlat_def, Matrix.of_apply, layerReluPrimalCoeff_apply]
  change (∑ l, ∑ i, y l i * (primalMultiOfFlat g l).mulVec (layerIn s l) i) - _ = _
  simp_rw [hterm]; dsimp only [layerIn]; ring

/-- Flat-coordinate decomposition of `phiRdMulti (dualMultiOfFlat h)` on `euclNorm (s 0) = 1`. -/
theorem phiRdMulti_dualMultiOfFlat_eq {d : ℕ} {dims : Fin (d + 3) → ℕ}
    {s : (j : Fin (d + 3)) → Fin (dims j) → ℝ} (hs0 : euclNorm (s 0) = 1)
    (y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ) (h : DualMultiIdx dims → ℝ) :
    phiRdMulti dims (dualMultiOfFlat h) s y =
      (∑ b : DualMultiIdx dims,
        Sum.elim
          (fun p : Σ l : Fin (d + 2), Fin (dims l.succ) ↦
            layerReluDualCoeff (((√(dims 0 : ℝ))⁻¹) ^ p.1.val)
              (if p.1.val = 0 then s p.1.castSucc else reluVec (s p.1.castSucc))
              (y p.1) (.inl p.2))
          (fun p : Σ l : Fin (d + 2), Fin (dims l.castSucc) ↦
            layerReluDualCoeff (((√(dims 0 : ℝ))⁻¹) ^ p.1.val)
              (if p.1.val = 0 then s p.1.castSucc else reluVec (s p.1.castSucc))
              (y p.1) (.inr p.2)) b * h b) +
      -(∑ l : Fin (d + 2), ∑ i : Fin (dims l.succ), y l i * s l.succ i) := by
  rw [phiRdMulti_def, dualMultiOfFlat_def, Fintype.sum_sum_type,
    Fintype.sum_sigma (f := fun p : Σ l : Fin (d + 2), Fin (dims l.succ) ↦ _),
    Fintype.sum_sigma (f := fun p : Σ l : Fin (d + 2), Fin (dims l.castSucc) ↦ _)]
  simp only [Sum.elim_inl, Sum.elim_inr, layerReluDualCoeff_def, mul_sub, Finset.sum_sub_distrib]
  have he0 := euclNorm_layerIn_eq hs0; dsimp only [layerIn] at he0; simp_rw [he0]
  have hinr : (∑ l : Fin (d + 2), ∑ a : Fin (dims l.castSucc), ((√(dims 0 : ℝ))⁻¹) ^ l.val *
        (if l.val = 0 then s l.castSucc else reluVec (s l.castSucc)) a * h (.inr ⟨l, a⟩)) =
      (∑ a : Fin (dims 0), s 0 a * h (.inr ⟨0, a⟩)) +
        ∑ l : Fin (d + 2), if l.val = 0 then 0 else ((√(dims 0 : ℝ))⁻¹) ^ l.val *
          (∑ a : Fin (dims l.castSucc), relu (s l.castSucc a) * h (.inr ⟨l, a⟩)) := by
    conv_lhs => rw [Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, zero_add]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun a _ ↦ by change 1 * s 0 a * h (.inr ⟨0, a⟩) = _; ring)
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [reluVec_apply]; ring)
  have hinl : (∑ l : Fin (d + 2), ∑ i : Fin (dims l.succ),
      (if l.val = 0 then 1 else euclNorm (reluVec (s l.castSucc))) * y l i * h (.inl ⟨l, i⟩)) =
      ∑ l : Fin (d + 2), ∑ i : Fin (dims l.succ),
        y l i * ((if l.val = 0 then 1 else euclNorm (reluVec (s l.castSucc))) * h (.inl ⟨l, i⟩)) :=
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hinr, hinl]; ring

/-- In a proportional regime with strictly positive ratios `α`, all layer dimensions are eventually
strictly positive. -/
theorem eventually_dimsMulti_pos {d : ℕ} {α : Fin (d + 3) → ℝ} (hα : ∀ j, 0 < α j)
    {m : ℕ → Fin (d + 3) → ℕ} (hprop : IsProportionalRegime m α) :
    ∀ᶠ n : ℕ in atTop, ∀ j : Fin (d + 3), 0 < m n j := by
  obtain ⟨_, _, hlim⟩ := (isProportionalRegime_iff m α).mp hprop
  refine Filter.eventually_all.mpr fun j ↦ ?_
  filter_upwards [(hlim j).eventually (lt_mem_nhds (hα j))] with n hn
  by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hn

end

/-! ### Part 2: Multi-Layer Gordon Comparison, Concentration, and Measurability -/

private lemma sum_sq_var_pos {d : ℕ} (R : Fin (d + 2) → ℝ) :
    0 < 2 * (1 + ∑ i : Fin (d + 1), R i.castSucc ^ 2) := by
  have hsum : 0 ≤ ∑ i : Fin (d + 1), R i.castSucc ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

private noncomputable def primalCoeffMulti {d : ℕ} {dims : Fin (d + 3) → ℕ}
    (s : (j : Fin (d + 3)) → Fin (dims j) → ℝ)
    (y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ) : PrimalMultiIdx dims → ℝ :=
  fun a ↦ layerReluPrimalCoeff (layerIn s a.1) (y a.1) a.2

private noncomputable def dualCoeffMulti {d : ℕ} {dims : Fin (d + 3) → ℕ}
    (s : (j : Fin (d + 3)) → Fin (dims j) → ℝ)
    (y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ) : DualMultiIdx dims → ℝ :=
  Sum.elim
    (fun p : Σ l : Fin (d + 2), Fin (dims l.succ) ↦
      layerReluDualCoeff (layerScale (dims 0) p.1) (layerIn s p.1) (y p.1) (.inl p.2))
    (fun p : Σ l : Fin (d + 2), Fin (dims l.castSucc) ↦
      layerReluDualCoeff (layerScale (dims 0) p.1) (layerIn s p.1) (y p.1) (.inr p.2))

private lemma sInf_sSup_multi_eq {d : ℕ} (mode : InjectivityMode) (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ)
    (Φ : ((j : Fin (d + 3)) → Fin (dims j) → ℝ) →
      ((l : Fin (d + 2)) → Fin (dims l.succ) → ℝ) → ℝ) :
    sInf {v : ℝ | ∃ s, euclNorm (s 0) = 1 ∧
      (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
      fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧ v = sSup {w : ℝ | ∃ y,
        (∀ l : Fin (d + 2), euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val) ∧ w = Φ s y}} =
      ⨅ p : ↥(outerSetMulti mode R dims), ⨆ q : ↥(innerSetMulti dims), Φ p.1 q.1 := by
  rw [← sInf_sSup_subtype_eq (outerSetMulti mode R dims) (innerSetMulti dims) Φ]
  congr 1; ext v
  simp only [Set.mem_ofPred_eq, mem_outerSetMulti_iff, mem_innerSetMulti_iff, and_assoc]

private lemma fRpMultiBall_primalMultiMeasEquiv_eq (mode : InjectivityMode) {d : ℕ}
    (R : Fin (d + 2) → ℝ) (dims : Fin (d + 3) → ℕ) (g : PrimalMultiIdx dims → ℝ) :
    fRpMultiBall mode R dims (primalMultiMeasEquiv dims g) = (√(dims 0 : ℝ))⁻¹ *
      (⨅ p : ↥(outerSetMulti mode R dims), ⨆ q : ↥(innerSetMulti dims),
        ((∑ a : PrimalMultiIdx dims, primalCoeffMulti p.1 q.1 a * g a) +
          -(∑ l : Fin (d + 2), ∑ i : Fin (dims l.succ), q.1 l i * p.1 l.succ i))) := by
  rw [primalMultiMeasEquiv_apply, fRpMultiBall_def, sInf_sSup_multi_eq]
  exact congrArg _ (iInf_congr fun p ↦ iSup_congr fun q ↦ phiRpMulti_primalMultiOfFlat_eq p.1 q.1 g)

private lemma fRdMultiBall_dualMultiMeasEquiv_eq (mode : InjectivityMode) {d : ℕ}
    (R : Fin (d + 2) → ℝ) (dims : Fin (d + 3) → ℕ) (h : DualMultiIdx dims → ℝ) :
    fRdMultiBall mode R dims (dualMultiMeasEquiv dims h) = (√(dims 0 : ℝ))⁻¹ *
      (⨅ p : ↥(outerSetMulti mode R dims), ⨆ q : ↥(innerSetMulti dims),
        ((∑ b : DualMultiIdx dims, dualCoeffMulti p.1 q.1 b * h b) +
          -(∑ l : Fin (d + 2), ∑ i : Fin (dims l.succ), q.1 l i * p.1 l.succ i))) := by
  rw [dualMultiMeasEquiv_apply, fRdMultiBall_def, sInf_sSup_multi_eq]
  exact congrArg _ (iInf_congr fun p ↦ iSup_congr fun q ↦
    phiRdMulti_dualMultiOfFlat_eq ((mem_outerSetMulti_iff mode R dims p.1).mp p.2).1 q.1 h)

private lemma sum_dual_split {d : ℕ} {dims : Fin (d + 3) → ℕ} (f : DualMultiIdx dims → ℝ)
    (g : (l : Fin (d + 2)) → Fin (dims l.succ) ⊕ Fin (dims l.castSucc) → ℝ)
    (hl : ∀ l i, f (.inl ⟨l, i⟩) = g l (.inl i)) (hr : ∀ l a, f (.inr ⟨l, a⟩) = g l (.inr a)) :
    (∑ b : DualMultiIdx dims, f b) =
      ∑ l : Fin (d + 2), ∑ u : Fin (dims l.succ) ⊕ Fin (dims l.castSucc), g l u := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ hl l i)
    (Finset.sum_congr rfl fun a _ ↦ hr l a)

private lemma gordon_hypotheses_multi (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ) :
    let X := ↥(outerSetMulti mode R dims); let Y := ↥(innerSetMulti dims)
    let A : X → Y → PrimalMultiIdx dims → ℝ := fun p q ↦ primalCoeffMulti p.1 q.1
    let B : X → Y → DualMultiIdx dims → ℝ := fun p q ↦ dualCoeffMulti p.1 q.1
    let det : X → Y → ℝ := fun p q ↦
      -(∑ l : Fin (d + 2), ∑ i : Fin (dims l.succ), q.1 l i * p.1 l.succ i)
    (∀ a, Continuous (Function.uncurry fun p q ↦ A p q a)) ∧
      (∀ b, Continuous (Function.uncurry fun p q ↦ B p q b)) ∧ Continuous (Function.uncurry det) ∧
      (∀ p : X, ∀ q : Y, ∑ a, A p q a ^ 2 ≤ ∑ b, B p q b ^ 2) ∧
      (∀ p p' : X, ∀ q q' : Y, ∑ a, (A p q a - A p' q' a) ^ 2 ≤ ∑ b, (B p q b - B p' q' b) ^ 2) ∧
      (∀ p : X, ∀ q q' : Y, ∑ b, (B p q b - B p q' b) ^ 2 ≤ ∑ a, (A p q a - A p q' a) ^ 2) := by
  intro X Y A B det
  have hp (j : Fin (d + 3)) : Continuous (fun pq : X × Y ↦ pq.1.1 j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
  have hq (l : Fin (d + 2)) : Continuous (fun pq : X × Y ↦ pq.2.1 l) :=
    (continuous_apply l).comp (continuous_subtype_val.comp continuous_snd)
  have hlayerIn (l : Fin (d + 2)) : Continuous (fun pq : X × Y ↦ layerIn pq.1.1 l) := by
    by_cases hl : l.val = 0
    · simpa only [layerIn, hl, ↓reduceIte] using hp l.castSucc
    · simp only [layerIn, hl, ↓reduceIte]; exact (continuous_reluVec _).comp (hp l.castSucc)
  have hq_norm (q : Y) (l : Fin (d + 2)) : euclNorm (q.1 l) = layerScale (dims 0) l :=
    (mem_innerSetMulti_iff dims q.1).mp q.2 l
  refine ⟨fun ⟨l, ⟨i, k⟩⟩ ↦ by
      simp only [A, primalCoeffMulti, layerReluPrimalCoeff_apply]
      exact ((continuous_apply i).comp (hq l)).mul ((continuous_apply k).comp (hlayerIn l)),
    ?_, (continuous_finsetSum _ fun l _ ↦ continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp (hq l)).mul ((continuous_apply i).comp (hp l.succ))).neg,
    ?_, ?_, ?_⟩
  · rintro (⟨l, i⟩ | ⟨l, k⟩)
    · simp only [B, dualCoeffMulti, Sum.elim_inl, layerReluDualCoeff_def]
      exact ((continuous_euclNorm _).comp (hlayerIn l)).mul ((continuous_apply i).comp (hq l))
    · simp only [B, dualCoeffMulti, Sum.elim_inr, layerReluDualCoeff_def]
      exact continuous_const.mul ((continuous_apply k).comp (hlayerIn l))
  · intro p q
    rw [Fintype.sum_sigma, sum_dual_split _ (fun l u ↦
      layerReluDualCoeff (layerScale (dims 0) l) (layerIn p.1 l) (q.1 l) u ^ 2)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    refine Finset.sum_le_sum fun l _ ↦ ?_; dsimp only [A, primalCoeffMulti]
    rw [layerRelu_primal_var_eq _ (hq_norm q l), layerRelu_dual_var_eq _ (hq_norm q l)]
    nlinarith [sq_nonneg (layerScale (dims 0) l * euclNorm (layerIn p.1 l))]
  · intro p p' q q'
    rw [Fintype.sum_sigma, sum_dual_split _ (fun l u ↦
      (layerReluDualCoeff (layerScale (dims 0) l) (layerIn p.1 l) (q.1 l) u -
        layerReluDualCoeff (layerScale (dims 0) l) (layerIn p'.1 l) (q'.1 l) u) ^ 2)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    exact Finset.sum_le_sum fun l _ ↦ sub_nonneg.mp (layerRelu_increment_sub_nonneg
      (layerIn p.1 l) (layerIn p'.1 l) (hq_norm q l) (hq_norm q' l))
  · intro p q q'
    rw [Fintype.sum_sigma, sum_dual_split _ (fun l u ↦
      (layerReluDualCoeff (layerScale (dims 0) l) (layerIn p.1 l) (q.1 l) u -
        layerReluDualCoeff (layerScale (dims 0) l) (layerIn p.1 l) (q'.1 l) u) ^ 2)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    exact Finset.sum_le_sum fun l _ ↦ le_of_eq (sub_eq_zero.mp
      (layerRelu_increment_sub_eq_zero_of_eq (layerIn p.1 l) (hq_norm q l) (hq_norm q' l)))

private lemma gordon_dualMulti_var_bnd {mode : InjectivityMode} {d : ℕ} {R : Fin (d + 2) → ℝ}
    (hR : ∀ j, 0 ≤ R j) (dims : Fin (d + 3) → ℕ)
    (p : ↥(outerSetMulti mode R dims)) (q : ↥(innerSetMulti dims)) :
    ∑ b : DualMultiIdx dims, dualCoeffMulti p.1 q.1 b ^ 2 ≤
      2 * (1 + ∑ i : Fin (d + 1), R i.castSucc ^ 2) := by
  have hp_mem := (mem_outerSetMulti_iff mode R dims p.1).mp p.2
  have hq_norm (l : Fin (d + 2)) : euclNorm (q.1 l) = layerScale (dims 0) l :=
    (mem_innerSetMulti_iff dims q.1).mp q.2 l
  rw [sum_dual_split _ (fun l u ↦
      layerReluDualCoeff (layerScale (dims 0) l) (layerIn p.1 l) (q.1 l) u ^ 2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
  simp_rw [layerRelu_dual_var_eq (layerIn p.1 _) (hq_norm _)]
  conv_lhs => rw [Fin.sum_univ_succ]
  have h0 : 2 * layerScale (dims 0) (0 : Fin (d + 2)) ^ 2 *
      euclNorm (layerIn p.1 (0 : Fin (d + 2))) ^ 2 = 2 := by
    rw [euclNorm_layerIn_eq hp_mem.1 0]; simp [layerScale]
  have hsum : ∑ i : Fin (d + 1),
      layerScale (dims 0) i.succ ^ 2 * euclNorm (layerIn p.1 i.succ) ^ 2 ≤
      ∑ i : Fin (d + 1), R i.castSucc ^ 2 := Finset.sum_le_sum fun i _ ↦ by
    have hnorm : euclNorm (layerIn p.1 i.succ) ≤
        R i.castSucc * √(dims 0 : ℝ) ^ (i.castSucc.val + 1) := by
      simp only [layerIn, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact (euclNorm_reluVec_le _).trans (hp_mem.2.1 i.castSucc)
    simpa [layerScale, Fin.val_succ, Fin.val_castSucc] using
      norm_inv_pow_sqrt_sq_mul_le (hR i.castSucc) (euclNorm_nonneg _) hnorm
  simp_rw [mul_assoc] at h0 ⊢; rw [h0, ← Finset.mul_sum]; linarith

public section

/-- `O(1 / √n)` Euclidean Lipschitz property of `G ↦ fRdMultiBall mode R dims G` on flat
`EuclideanSpace ℝ (DualMultiIdx dims)`. -/
theorem lipschitzWith_fRdMultiBall (mode : InjectivityMode) {d : ℕ} {R : Fin (d + 2) → ℝ}
    (hR : ∀ j, 0 ≤ R j) (dims : Fin (d + 3) → ℕ) [∀ j, NeZero (dims j)] :
    LipschitzWith
      (⟨√(2 * (1 + ∑ i : Fin (d + 1), R i.castSucc ^ 2)) / √(dims 0 : ℝ), by positivity⟩ : ℝ≥0)
      (fun u : EuclideanSpace ℝ (DualMultiIdx dims) ↦
        fRdMultiBall mode R dims (dualMultiOfFlat u.ofLp)) := by
  obtain ⟨_, _⟩ := outerMulti_compact_nonempty mode hR dims
  obtain ⟨_, _⟩ := innerMulti_compact_nonempty dims
  obtain ⟨_, _, hdet, _, _, _⟩ := gordon_hypotheses_multi mode R dims
  have hconst : (⟨(√(dims 0 : ℝ))⁻¹ * √(2 * (1 + ∑ i : Fin (d + 1), R i.castSucc ^ 2)),
        by positivity⟩ : ℝ≥0) =
      ⟨√(2 * (1 + ∑ i : Fin (d + 1), R i.castSucc ^ 2)) / √(dims 0 : ℝ), by positivity⟩ := by
    ext; simp [div_eq_inv_mul]
  rw [show (fun u : EuclideanSpace ℝ (DualMultiIdx dims) ↦ fRdMultiBall mode R dims
        (dualMultiOfFlat u.ofLp)) = _ from funext fun u ↦ by
      rw [← dualMultiMeasEquiv_apply dims u.ofLp, fRdMultiBall_dualMultiMeasEquiv_eq], ← hconst]
  exact lipschitzWith_iInf_iSup_linear
    (fun (p : ↥(outerSetMulti mode R dims)) (q : ↥(innerSetMulti dims)) ↦ dualCoeffMulti p.1 q.1)
    _ hdet (inv_nonneg.mpr (Real.sqrt_nonneg (dims 0 : ℝ))) (by positivity)
    (gordon_dualMulti_var_bnd hR dims)

/-- Measurability of `G ↦ fRdMultiBall mode R dims G`. -/
theorem measurable_fRdMultiBall (mode : InjectivityMode) {d : ℕ} {R : Fin (d + 2) → ℝ}
    (hR : ∀ j, 0 ≤ R j) (dims : Fin (d + 3) → ℕ) [∀ j, NeZero (dims j)] :
    Measurable (fun G : GaussianDualMulti dims ↦ fRdMultiBall mode R dims G) :=
  measurable_of_flat_equiv (dualMultiMeasEquiv dims) (by
    rw [show ((fun G : GaussianDualMulti dims ↦ fRdMultiBall mode R dims G) ∘
          ⇑(dualMultiMeasEquiv dims)) = fun h ↦ fRdMultiBall mode R dims (dualMultiOfFlat h) from
      funext fun h ↦ congrArg _ (dualMultiMeasEquiv_apply dims h)]
    exact (lipschitzWith_fRdMultiBall mode hR dims).continuous.comp (PiLp.continuous_toLp 2 _))

/-- Measurability of `W ↦ fRpMultiBall mode R dims W`. -/
theorem measurable_fRpMultiBall (mode : InjectivityMode) {d : ℕ} {R : Fin (d + 2) → ℝ}
    (hR : ∀ j, 0 ≤ R j) (dims : Fin (d + 3) → ℕ) [∀ j, NeZero (dims j)] :
    Measurable (fun W : (l : Fin (d + 2)) →
        Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ ↦ fRpMultiBall mode R dims W) := by
  obtain ⟨_, _⟩ := outerMulti_compact_nonempty mode hR dims
  obtain ⟨_, _⟩ := innerMulti_compact_nonempty dims
  obtain ⟨_, _, hdet, hdiag, _, _⟩ := gordon_hypotheses_multi mode R dims
  refine measurable_of_flat_equiv (primalMultiMeasEquiv dims) ?_
  have hc := continuous_scaled_iInf_iSup_flat
    (fun (p : ↥(outerSetMulti mode R dims)) (q : ↥(innerSetMulti dims)) ↦ primalCoeffMulti p.1 q.1)
    _ hdet (inv_nonneg.mpr (Real.sqrt_nonneg (dims 0 : ℝ))) (by positivity)
    (fun p q ↦ (hdiag p q).trans (gordon_dualMulti_var_bnd hR dims p q))
  rwa [show ((fun W : (l : Fin (d + 2)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc))
        ℝ ↦ fRpMultiBall mode R dims W) ∘ ⇑(primalMultiMeasEquiv dims)) = _ from
    funext fun g ↦ fRpMultiBall_primalMultiMeasEquiv_eq mode R dims g]

/-- **Multi-Layer Continuum Gordon Expectation Comparison**:
`𝔼[fRdMultiBall] ≤ 𝔼[fRpMultiBall]` for all `R ≥ 0` and positive dimensions. -/
theorem integral_fRdMultiBall_le_integral_fRpMultiBall (mode : InjectivityMode) {d : ℕ}
    {R : Fin (d + 2) → ℝ} (hR : ∀ j, 0 ≤ R j) (dims : Fin (d + 3) → ℕ) [∀ j, NeZero (dims j)] :
    ∫ G, fRdMultiBall mode R dims G ∂gaussianDualMultiMeasure dims ≤
      ∫ W, fRpMultiBall mode R dims W ∂matrixChainMeasure dims (fun _ ↦ 1) := by
  obtain ⟨_, _⟩ := outerMulti_compact_nonempty mode hR dims
  obtain ⟨_, _⟩ := innerMulti_compact_nonempty dims
  obtain ⟨hAc, hBc, hdet, _, hcross, hrow⟩ := gordon_hypotheses_multi mode R dims
  exact integral_scaled_le_of_gordon (primalMultiMeasEquiv dims) (dualMultiMeasEquiv dims)
    (measurePreserving_primalMultiMeasEquiv dims) (measurePreserving_dualMultiMeasEquiv dims)
    _ _ _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) _ _
    (fRpMultiBall_primalMultiMeasEquiv_eq mode R dims)
    (fRdMultiBall_dualMultiMeasEquiv_eq mode R dims) hAc hBc hdet hcross hrow

/-- **Multi-Layer Continuum Gordon Lower-Tail Comparison**:
For any `lam : ℝ` and `0 < ε`, `ℙ(fRpMultiBall ≤ lam - ε) ≤ ε⁻¹ * 𝔼[max 0 (lam - fRdMultiBall)]`. -/
theorem measureReal_fRpMultiBall_le_sub_le (mode : InjectivityMode) {d : ℕ} {R : Fin (d + 2) → ℝ}
    (hR : ∀ j, 0 ≤ R j) (dims : Fin (d + 3) → ℕ) [∀ j, NeZero (dims j)]
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (matrixChainMeasure dims (fun _ ↦ 1)).real {W | fRpMultiBall mode R dims W ≤ lam - ε} ≤
      ε⁻¹ * ∫ G, max 0 (lam - fRdMultiBall mode R dims G) ∂gaussianDualMultiMeasure dims := by
  obtain ⟨_, _⟩ := outerMulti_compact_nonempty mode hR dims
  obtain ⟨_, _⟩ := innerMulti_compact_nonempty dims
  obtain ⟨hAc, hBc, hdet, hdiag, hcross, hrow⟩ := gordon_hypotheses_multi mode R dims
  exact measureReal_scaled_le_sub_le_of_gordon
    (primalMultiMeasEquiv dims) (dualMultiMeasEquiv dims)
    (measurePreserving_primalMultiMeasEquiv dims) (measurePreserving_dualMultiMeasEquiv dims)
    _ _ _ (inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos (dims 0)))) _ _
    (fRpMultiBall_primalMultiMeasEquiv_eq mode R dims)
    (fRdMultiBall_dualMultiMeasEquiv_eq mode R dims)
    (measurable_fRpMultiBall mode hR dims) lam hε hAc hBc hdet hdiag hcross hrow

/-- **Multi-Layer Gaussian Lipschitz Concentration**:
`ℙ(|fRdMultiBall - 𝔼[fRdMultiBall]| ≥ ε) ≤ 2 * exp(-(dims 0 * ε^2 / (2 * (2 * (1 + ∑ i, R i^2)))))`.
-/
theorem measureReal_abs_fRdMultiBall_sub_integral_ge_le (mode : InjectivityMode) {d : ℕ}
    {R : Fin (d + 2) → ℝ} (hR : ∀ j, 0 ≤ R j) (dims : Fin (d + 3) → ℕ)
    [∀ j, NeZero (dims j)] {ε : ℝ} (hε : 0 ≤ ε) :
    (gaussianDualMultiMeasure dims).real
        {G | ε ≤ |fRdMultiBall mode R dims G -
          ∫ G', fRdMultiBall mode R dims G' ∂gaussianDualMultiMeasure dims|} ≤
      2 * Real.exp
        (-((dims 0 : ℝ) * ε ^ 2 / (2 * (2 * (1 + ∑ i : Fin (d + 1), R i.castSucc ^ 2))))) :=
  measureReal_abs_sub_integral_ge_le_of_flat (dualMultiMeasEquiv dims)
    (measurePreserving_dualMultiMeasEquiv dims) (NeZero.pos (dims 0)) (sum_sq_var_pos R)
    (fRdMultiBall mode R dims) (measurable_fRdMultiBall mode hR dims)
    (by simpa only [dualMultiMeasEquiv_apply] using lipschitzWith_fRdMultiBall mode hR dims) hε

end

/-! ### Part 3: Asymptotic Probability Transfer, Ball Coercion, and Multi-Layer RDT Theorem -/

private lemma radius_pos_of_bounds {d : ℕ} {α : Fin (d + 3) → ℝ} {R : Fin (d + 2) → ℝ}
    (hR0 : 2 * (√(α 1) + 1) < R 0)
    (hRsucc : ∀ i : Fin (d + 1),
      2 * R i.castSucc * (√(α i.succ.succ) + √(α i.succ.castSucc)) < R i.succ) :
    ∀ j : Fin (d + 2), 0 < R j := fun j ↦ Fin.induction (by nlinarith [Real.sqrt_nonneg (α 1)])
  (fun i hi ↦ by
    have := add_nonneg (Real.sqrt_nonneg (α i.succ.succ)) (Real.sqrt_nonneg (α i.succ.castSucc))
    nlinarith [hRsucc i]) j

public section

/-- First implication of multi-layer RDT: `0 < phi0_MultiBall` implies `ℙ(0 < fRdMultiBall) → 1`.
-/
theorem tendsto_measureReal_fRdMultiBall_pos (mode : InjectivityMode) {d : ℕ}
    {α : Fin (d + 3) → ℝ} {R : Fin (d + 2) → ℝ} (hR : ∀ j, 0 ≤ R j)
    {m : ℕ → Fin (d + 3) → ℕ} (hprop : IsProportionalRegime m α) (hα : ∀ j, 0 < α j)
    (hconv : ∃ L : ℝ, Tendsto (fun n ↦ ∫ G, fRdMultiBall mode R (m n) G
      ∂gaussianDualMultiMeasure (m n)) atTop (nhds L))
    (hphi : 0 < phi0_MultiBall mode R m) :
    Tendsto (fun n ↦ (gaussianDualMultiMeasure (m n)).real
      {G | 0 < fRdMultiBall mode R (m n) G}) atTop (nhds 1) := by
  classical
  obtain ⟨hm0, _, _⟩ := (isProportionalRegime_iff m α).mp hprop
  have hdims := eventually_dimsMulti_pos hα hprop
  let f : ∀ n, GaussianDualMulti (m n) → ℝ :=
    fun n G ↦ if ∀ j, 0 < m n j then fRdMultiBall mode R (m n) G else 0
  have hf_eq {n : ℕ} (hn : ∀ j, 0 < m n j) : f n = fRdMultiBall mode R (m n) :=
    funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hn h
  have hf_m (n : ℕ) : Measurable (f n) := by
    by_cases hn : ∀ j, 0 < m n j
    · have : ∀ j, NeZero (m n j) := fun j ↦ ⟨(hn j).ne'⟩
      rw [hf_eq hn]; exact measurable_fRdMultiBall mode hR (m n)
    · rw [show f n = fun _ ↦ 0 from funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn]
      exact measurable_const
  obtain ⟨L, hL⟩ := hconv
  have hL_f : Tendsto (fun n ↦ ∫ G, f n G ∂gaussianDualMultiMeasure (m n)) atTop (nhds L) :=
    hL.congr' (hdims.mono fun n hn ↦ by rw [← hf_eq hn])
  refine (tendsto_measureReal_pos_of_concentration (fun n ↦ gaussianDualMultiMeasure (m n)) f
    hf_m _ (phi0_MultiBall mode R m) (sum_sq_var_pos R) hphi ⟨L, hL_f⟩
    (by rw [phi0_MultiBall_def, hL.limUnder_eq, hL_f.limUnder_eq])
    (hdims.mono fun n hn ↦ by
      have : ∀ j, NeZero (m n j) := fun j ↦ ⟨(hn j).ne'⟩
      have h1 := measureReal_abs_fRdMultiBall_sub_integral_ge_le mode hR (m n)
        (ε := phi0_MultiBall mode R m / 2) (by positivity)
      rwa [← hf_eq hn, hm0 n] at h1)).congr' (hdims.mono fun n hn ↦ by rw [hf_eq hn])

/-- Second implication of multi-layer RDT (ball-regularized): `0 < phi0_MultiBall` implies
`ℙ(phi0_MultiBall / 4 < fRpMultiBall) → 1`. -/
theorem tendsto_measureReal_fRpMultiBall_gt_pos (mode : InjectivityMode) {d : ℕ}
    {α : Fin (d + 3) → ℝ} {R : Fin (d + 2) → ℝ} (hR : ∀ j, 0 ≤ R j)
    {m : ℕ → Fin (d + 3) → ℕ} (hprop : IsProportionalRegime m α) (hα : ∀ j, 0 < α j)
    (hconv : ∃ L : ℝ, Tendsto (fun n ↦ ∫ G, fRdMultiBall mode R (m n) G
      ∂gaussianDualMultiMeasure (m n)) atTop (nhds L))
    (hphi : 0 < phi0_MultiBall mode R m) :
    Tendsto (fun n ↦ (matrixChainMeasure (m n) (fun _ ↦ 1)).real
      {W | phi0_MultiBall mode R m / 4 < fRpMultiBall mode R (m n) W}) atTop (nhds 1) := by
  let φ := phi0_MultiBall mode R m
  let V : ℝ := 2 * (1 + ∑ i : Fin (d + 1), R i.castSucc ^ 2)
  have hV : 0 < V := sum_sq_var_pos R
  obtain ⟨hm0, _, _⟩ := (isProportionalRegime_iff m α).mp hprop
  obtain ⟨L, hL⟩ := hconv
  have hLφ : L = φ := by simpa [φ, phi0_MultiBall_def] using hL.limUnder_eq.symm
  have hmean_ev : ∀ᶠ n : ℕ in atTop, φ / 2 + φ / 4 ≤
      ∫ G, fRdMultiBall mode R (m n) G ∂gaussianDualMultiMeasure (m n) :=
    ((hLφ ▸ hL).eventually (lt_mem_nhds (by linarith : φ / 2 + φ / 4 < φ))).mono fun _ h ↦ h.le
  let a := (φ / 4) ^ 2 / (2 * V)
  have ha : 0 < a := by positivity
  have hlim0 : Tendsto (fun n : ℕ ↦ (V / (φ / 4) ^ 2) * Real.exp (-a * (n : ℝ)))
      atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr ha) tendsto_natCast_atTop_atTop)).const_mul (V / (φ / 4) ^ 2)
  refine tendsto_measureReal_one_of_one_sub_le (fun n ↦ matrixChainMeasure (m n) (fun _ ↦ 1))
    (fun n ↦ {W | φ / 4 < fRpMultiBall mode R (m n) W}) _ hlim0 ?_
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_dimsMulti_pos hα hprop, hmean_ev]
    with n hn1 hdims hmean
  have : ∀ j, NeZero (m n j) := fun j ↦ ⟨(hdims j).ne'⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hmpD := measurePreserving_dualMultiMeasEquiv (m n)
  have hmean_flat : φ / 2 + φ / 4 ≤ ∫ h, fRdMultiBall mode R (m n) (dualMultiOfFlat h)
      ∂Measure.pi fun _ : DualMultiIdx (m n) ↦ gaussianReal 0 1 := by
    rw [← hmpD.integral_comp' (fRdMultiBall mode R (m n))] at hmean
    simpa only [dualMultiMeasEquiv_apply] using hmean
  have hKpos : (0 : ℝ) <
      (⟨√(2 * (1 + ∑ i : Fin (d + 1), R i.castSucc ^ 2)) / √(m n 0 : ℝ), by positivity⟩ :
        ℝ≥0) := by
    change 0 < √(2 * (1 + ∑ i : Fin (d + 1), R i.castSucc ^ 2)) / √(m n 0 : ℝ)
    exact div_pos (Real.sqrt_pos.mpr hV) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdims 0)))
  have hmgf := integral_max_zero_sub_le_of_lipschitzWith (lipschitzWith_fRdMultiBall mode hR (m n))
    hKpos (by positivity : 0 < φ / 4) hmean_flat
  have hKsq : (√V / √(m n 0 : ℝ)) ^ 2 = V / (n : ℝ) := by
    rw [div_pow, Real.sq_sqrt hV.le, hm0 n, Real.sq_sqrt hn_pos.le]
  have hmgf' : (φ / 4)⁻¹ * ∫ G, max 0 (φ / 2 - fRdMultiBall mode R (m n) G)
        ∂gaussianDualMultiMeasure (m n) ≤ (V / (φ / 4) ^ 2) * Real.exp (-a * (n : ℝ)) := by
    rw [← hmpD.integral_comp' (fun G ↦ max 0 (φ / 2 - fRdMultiBall mode R (m n) G))]
    simp only [dualMultiMeasEquiv_apply]
    have hsimp : (φ / 4)⁻¹ * (((√V / √(m n 0 : ℝ)) ^ 2 / (φ / 4)) *
          Real.exp (-(φ / 4) ^ 2 / (2 * (√V / √(m n 0 : ℝ)) ^ 2))) =
        ((n : ℝ)⁻¹ * (V / (φ / 4) ^ 2)) * Real.exp (-a * (n : ℝ)) := by
      rw [hKsq]; dsimp [a]; field_simp [hn_pos.ne', hV.ne', (show φ / 4 ≠ 0 by positivity)]
    exact ((mul_le_mul_of_nonneg_left hmgf (by positivity)).trans_eq hsimp).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast hn1))) (Real.exp_pos _).le)
  have hle_tail : (matrixChainMeasure (m n) (fun _ ↦ 1)).real
      {W | fRpMultiBall mode R (m n) W ≤ φ / 4} ≤ (V / (φ / 4) ^ 2) * Real.exp (-a * (n : ℝ)) :=
    ((by ring : φ / 2 - φ / 4 = φ / 4) ▸ measureReal_fRpMultiBall_le_sub_le mode hR (m n)
      (φ / 2) (by positivity : 0 < φ / 4)).trans hmgf'
  have hmeas_le : MeasurableSet
      {W : (l : Fin (d + 2)) → Matrix (Fin (m n l.succ)) (Fin (m n l.castSucc)) ℝ |
        fRpMultiBall mode R (m n) W ≤ φ / 4} :=
    measurableSet_le (measurable_fRpMultiBall mode hR (m n)) measurable_const
  have hcompl : {W : (l : Fin (d + 2)) → Matrix (Fin (m n l.succ)) (Fin (m n l.castSucc)) ℝ |
        fRpMultiBall mode R (m n) W ≤ φ / 4}ᶜ =
      {W | φ / 4 < fRpMultiBall mode R (m n) W} := by
    ext W; simp [not_le]
  have hcompl_eq := probReal_compl_eq_one_sub
    (μ := matrixChainMeasure (m n) (fun _ ↦ 1)) hmeas_le
  rw [hcompl] at hcompl_eq
  linarith

/-- Reusable multi-layer operator-norm ball-to-unconstrained probability bridge: if
`ℙ(c < fRpMultiBall mode R (m n) W) → 1` with `0 < c` and admissible radii `R`, then
`ℙ(0 < fRpMulti mode (m n) W) → 1`. -/
theorem tendsto_measureReal_fRpMulti_pos_of_ball (mode : InjectivityMode) {d : ℕ}
    {α : Fin (d + 3) → ℝ} {R : Fin (d + 2) → ℝ} {c : ℝ} (hc : 0 < c) (hα : ∀ j, 0 < α j)
    (hR0 : 2 * (√(α 1) + 1) < R 0)
    (hRsucc : ∀ i : Fin (d + 1),
      2 * R i.castSucc * (√(α i.succ.succ) + √(α i.succ.castSucc)) < R i.succ)
    {m : ℕ → Fin (d + 3) → ℕ} (hprop : IsProportionalRegime m α)
    (hball : Tendsto (fun n ↦ (matrixChainMeasure (m n) (fun _ ↦ 1)).real
      {W | c < fRpMultiBall mode R (m n) W}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (matrixChainMeasure (m n) (fun _ ↦ 1)).real
      {W | 0 < fRpMulti mode (m n) W}) atTop (nhds 1) := by
  classical
  have hR_pos := radius_pos_of_bounds hR0 hRsucc
  obtain ⟨hm0, hα0, hlim⟩ := (isProportionalRegime_iff m α).mp hprop
  let C : Fin (d + 2) → ℝ :=
    Fin.cases (R 0 / 2) fun i : Fin (d + 1) ↦ R i.succ / (2 * R i.castSucc)
  have hC : ∀ l : Fin (d + 2), √(α l.succ) + √(α l.castSucc) < C l := fun l ↦
    Fin.cases (by simp [C, hα0]; linarith) (fun i ↦ by
      simp only [C, Fin.cases_succ]; rw [lt_div_iff₀ (mul_pos zero_lt_two (hR_pos i.castSucc))]
      nlinarith [hRsucc i]) l
  let μ := fun n ↦ matrixChainMeasure (m n) (fun _ ↦ 1)
  let S_op (l : Fin (d + 2)) (n : ℕ) :=
    {W : (k : Fin (d + 2)) → Matrix (Fin (m n k.succ)) (Fin (m n k.castSucc)) ℝ |
      ‖(W l).toEuclideanLin.toContinuousLinearMap‖ ≤ C l * √(n : ℝ)}
  let S_ball (n : ℕ) := if ∀ j, 0 < m n j then {W | c < fRpMultiBall mode R (m n) W} else Set.univ
  have hS_op_m (l : Fin (d + 2)) (n : ℕ) : MeasurableSet (S_op l n) :=
    (measurableSet_opNorm_le _ _ _).preimage (measurable_pi_apply l)
  have hS_ball_m (n : ℕ) : MeasurableSet (S_ball n) := by
    dsimp only [S_ball]; split_ifs with hd
    · have : ∀ j, NeZero (m n j) := fun j ↦ ⟨(hd j).ne'⟩
      exact measurableSet_lt measurable_const
        (measurable_fRpMultiBall mode (fun j ↦ (hR_pos j).le) (m n))
    · exact MeasurableSet.univ
  have hS_op_t (l : Fin (d + 2)) : Tendsto (fun n ↦ (μ n).real (S_op l n)) atTop (nhds 1) := by
    refine (tendsto_measureReal_opNorm_le (hlim l.succ) (hlim l.castSucc) (hC l)).congr fun n ↦ ?_
    have hμ_eq : μ n = Measure.pi fun l : Fin (d + 2) ↦
        stdGaussianMatrix (m n l.succ) (m n l.castSucc) := by
      dsimp only [μ]; rw [matrixChainMeasure_def]; congr 1; funext k
      exact scaledGaussianMatrix_one _ _
    have hmp := MeasureTheory.measurePreserving_eval
      (fun k : Fin (d + 2) ↦ stdGaussianMatrix (m n k.succ) (m n k.castSucc)) l
    rw [← hμ_eq] at hmp
    exact (hmp.measureReal_preimage (measurableSet_opNorm_le _ _ _).nullMeasurableSet).symm
  have hS_ball_t : Tendsto (fun n ↦ (μ n).real (S_ball n)) atTop (nhds 1) :=
    hball.congr' ((eventually_dimsMulti_pos hα hprop).mono fun n hd ↦ by
      dsimp only [μ, S_ball]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h])
  let Good (n : ℕ) := (⋂ l : Fin (d + 2), S_op l n) ∩ S_ball n
  let err (n : ℕ) : ℝ :=
    (∑ l : Fin (d + 2), (1 - (μ n).real (S_op l n))) + (1 - (μ n).real (S_ball n))
  have herr_t : Tendsto err atTop (nhds 0) := by
    simpa [err] using (tendsto_finsetSum Finset.univ fun l _ ↦
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hS_op_t l)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hS_ball_t)
  have hGood_t : Tendsto (fun n ↦ (μ n).real (Good n)) atTop (nhds 1) := by
    refine tendsto_measureReal_one_of_one_sub_le μ Good err herr_t (Eventually.of_forall fun n ↦ ?_)
    have hcompl_sub : (Good n)ᶜ ⊆ (⋃ l : Fin (d + 2), (S_op l n)ᶜ) ∪ (S_ball n)ᶜ := fun W hW ↦ by
      simpa only [Good, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter, not_and_or,
        not_forall, Set.mem_union, Set.mem_iUnion] using hW
    have hbi := measureReal_biUnion_finset_le (μ := μ n) Finset.univ (fun l ↦ (S_op l n)ᶜ)
    simp only [Finset.mem_univ, Set.iUnion_true] at hbi
    have hle := (measureReal_mono hcompl_sub).trans
      ((measureReal_union_le _ _).trans (add_le_add hbi le_rfl))
    rw [probReal_compl_eq_one_sub ((MeasurableSet.iInter fun l ↦ hS_op_m l n).inter (hS_ball_m n)),
      probReal_compl_eq_one_sub (hS_ball_m n)] at hle
    simp_rw [fun l ↦ probReal_compl_eq_one_sub (μ := μ n) (hS_op_m l n)] at hle
    dsimp only [err]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hGood_t tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_dimsMulti_pos hα hprop] with n hd
  have : ∀ j, NeZero (m n j) := fun j ↦ ⟨(hd j).ne'⟩
  refine measureReal_mono fun W ⟨hWop, hWb⟩ ↦ ?_
  simp only [Set.mem_iInter, S_op, Set.mem_ofPred_eq] at hWop
  dsimp only [S_ball] at hWb; rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h] at hWb
  have hm0_sqrt : √(n : ℝ) = √(m n 0 : ℝ) := by rw [hm0 n]
  have hW0 : ∀ x, euclNorm ((W 0).mulVec x) ≤ (R 0 / 2) * √(m n 0 : ℝ) * euclNorm x := fun x ↦
    (euclNorm_mulVec_le_of_opNorm (W 0) x).trans (mul_le_mul_of_nonneg_right
      (by simpa only [C, Fin.cases_zero, hm0_sqrt] using hWop 0) (euclNorm_nonneg _))
  have hWsucc : ∀ i : Fin (d + 1), ∀ u, euclNorm ((W i.succ).mulVec u) ≤
      (R i.succ / (2 * R i.castSucc)) * √(m n 0 : ℝ) * euclNorm u := fun i u ↦
    (euclNorm_mulVec_le_of_opNorm (W i.succ) u).trans (mul_le_mul_of_nonneg_right
      (by simpa only [C, Fin.cases_succ, hm0_sqrt] using hWop i.succ) (euclNorm_nonneg _))
  exact lt_of_lt_of_le (lt_min (hc.trans hWb) ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    fun j _ ↦ half_pos (hR_pos j))) (min_fRpMultiBall_le_fRpMulti mode hR_pos (m n) W hW0 hWsucc)

/-- Measurability of `{W | 0 < fRpMulti mode dims W}` for positive dimensions. -/
theorem measurableSet_fRpMulti_pos (mode : InjectivityMode) {d : ℕ} (dims : Fin (d + 3) → ℕ)
    [∀ j : Fin (d + 3), NeZero (dims j)] :
    MeasurableSet {W : (l : Fin (d + 2)) →
        Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ | 0 < fRpMulti mode dims W} := by
  have hsn_pos : 0 < √(dims 0 : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos (dims 0)))
  have hle_iff (c : ℝ)
      (W : (l : Fin (d + 2)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
      c ≤ fRpMulti mode dims W ↔ ∀ k : ℕ, c ≤ fRpMultiBall mode (fun _ ↦ (k : ℝ)) dims W := by
    let term (s : (j : Fin (d + 3)) → Fin (dims j) → ℝ) : ℝ := ∑ l : Fin (d + 2),
      ((√(dims 0 : ℝ))⁻¹) ^ l.val * euclNorm ((W l).mulVec (layerIn s l) - s l.succ)
    have hterm_nn (s) : 0 ≤ term s :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (euclNorm_nonneg _)
    let S : Set ℝ := {v | ∃ s, euclNorm (s 0) = 1 ∧
      fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧ v = term s}
    let Sball (k : ℕ) : Set ℝ := {v | ∃ s, euclNorm (s 0) = 1 ∧
      (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ (k : ℝ) * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
      fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧ v = term s}
    let s₀ : (j : Fin (d + 3)) → Fin (dims j) → ℝ :=
      Fin.cases (motive := fun j : Fin (d + 3) ↦ Fin (dims j) → ℝ)
        ((1 : ℝ) • Pi.single 0 1) (fun _ ↦ 0)
    have hSball_ne (k : ℕ) : (Sball k).Nonempty := ⟨_, s₀, euclNorm_single_eq zero_le_one,
      fun j ↦ by simp only [s₀, Fin.cases_succ, euclNorm_zero]; positivity,
      by change fInj mode (dims 0) (s₀ (Fin.last (d + 1)).succ) < 0
         simp only [s₀, Fin.cases_succ]
         exact fInj_zero_lt_zero mode (dims 0) (dims (Fin.last (d + 1)).succ), rfl⟩
    have hSne : S.Nonempty := let ⟨v₀, s, hs0, _, hfi, hv₀⟩ := hSball_ne 0; ⟨v₀, s, hs0, hfi, hv₀⟩
    have hSbdd : BddBelow S := ⟨0, fun _ ⟨s, _, _, hv⟩ ↦ hv ▸ hterm_nn s⟩
    constructor
    · intro hc k
      have hle_inf := csInf_le_csInf hSbdd (hSball_ne k)
        fun _ ⟨s, hs0, _, hfi, hv⟩ ↦ ⟨s, hs0, hfi, hv⟩
      rw [fRpMulti_eq_sInf_norm] at hc; rw [fRpMultiBall_eq_sInf_norm]
      change c ≤ (√(dims 0 : ℝ))⁻¹ * sInf S at hc
      change c ≤ (√(dims 0 : ℝ))⁻¹ * sInf (Sball k)
      exact hc.trans (mul_le_mul_of_nonneg_left hle_inf (inv_nonneg.mpr hsn_pos.le))
    · intro hall; rw [fRpMulti_eq_sInf_norm]; change c ≤ (√(dims 0 : ℝ))⁻¹ * sInf S
      have hle_sInf : c * √(dims 0 : ℝ) ≤ sInf S := by
        refine le_csInf hSne fun v ⟨s, hs0, hfi, hv⟩ ↦ hv ▸ ?_
        obtain ⟨k, hk⟩ := exists_nat_ge (Finset.univ.sup' Finset.univ_nonempty
          fun j : Fin (d + 2) ↦ euclNorm (s j.succ) / √(dims 0 : ℝ) ^ (j.val + 1))
        have hk_bound (j : Fin (d + 2)) :
            euclNorm (s j.succ) ≤ (k : ℝ) * √(dims 0 : ℝ) ^ (j.val + 1) :=
          (div_le_iff₀ (pow_pos hsn_pos _)).mp ((Finset.le_sup' (fun j : Fin (d + 2) ↦
            euclNorm (s j.succ) / √(dims 0 : ℝ) ^ (j.val + 1)) (Finset.mem_univ j)).trans hk)
        have hball_k := hall k; rw [fRpMultiBall_eq_sInf_norm] at hball_k
        change c ≤ (√(dims 0 : ℝ))⁻¹ * sInf (Sball k) at hball_k
        have hcs : c * √(dims 0 : ℝ) ≤ sInf (Sball k) :=
          (mul_le_mul_of_nonneg_right hball_k hsn_pos.le).trans_eq (by
            rw [mul_comm (√(dims 0 : ℝ))⁻¹, mul_assoc, inv_mul_cancel₀ hsn_pos.ne', mul_one])
        exact hcs.trans (csInf_le ⟨0, fun _ ⟨s', _, _, _, hv'⟩ ↦ hv' ▸ hterm_nn s'⟩
          ⟨s, hs0, hk_bound, hfi, rfl⟩)
      exact (by rw [mul_comm, mul_assoc, mul_inv_cancel₀ hsn_pos.ne', mul_one] :
          c = (√(dims 0 : ℝ))⁻¹ * (c * √(dims 0 : ℝ))) ▸
        mul_le_mul_of_nonneg_left hle_sInf (inv_nonneg.mpr hsn_pos.le)
  have hset : {W : (l : Fin (d + 2)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ |
        0 < fRpMulti mode dims W} =
      ⋃ r : ℕ, ⋂ k : ℕ, {W | ((r : ℝ) + 1)⁻¹ ≤ fRpMultiBall mode (fun _ ↦ (k : ℝ)) dims W} := by
    ext W; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, ← hle_iff]
    exact ⟨fun h ↦ exists_nat_one_div_lt h |>.imp fun r hr ↦ by simpa [one_div] using hr.le,
      fun ⟨r, hr⟩ ↦ lt_of_lt_of_le (by positivity) hr⟩
  rw [hset]
  exact MeasurableSet.iUnion fun r ↦ MeasurableSet.iInter fun k ↦ measurableSet_le measurable_const
    (measurable_fRpMultiBall mode (fun _ ↦ Nat.cast_nonneg k) dims)

/-- **Multi-Layer Random Duality Theorem (Section 3.2)**: Under a proportional regime `m` with
positive expansion profile `α`, typically injective `(d + 1)`-layer prefix subnetwork, convergent
ball-regularized random dual expectation `𝔼[fRdMultiBall]`, and positive limit `0 < phi0_MultiBall`
for admissible ball radii `R`, the `(d + 2)`-layer Gaussian ReLU network is typically injective in
`mode`. -/
theorem isTypicallyInjectiveByMode_multi_of_phi0_MultiBall_pos (mode : InjectivityMode) {d : ℕ}
    {α : Fin (d + 3) → ℝ} {R : Fin (d + 2) → ℝ} (hα : ∀ j, 0 < α j)
    (hR0 : 2 * (√(α 1) + 1) < R 0)
    (hRsucc : ∀ i : Fin (d + 1),
      2 * R i.castSucc * (√(α i.succ.succ) + √(α i.succ.castSucc)) < R i.succ)
    {m : ℕ → Fin (d + 3) → ℕ} (hprop : IsProportionalRegime m α)
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hconv : ∃ L : ℝ, Tendsto (fun n ↦ ∫ G, fRdMultiBall mode R (m n) G
      ∂gaussianDualMultiMeasure (m n)) atTop (nhds L))
    (hphi : 0 < phi0_MultiBall mode R m) :
    IsTypicallyInjectiveByMode mode m :=
  isTypicallyInjectiveByMode_succ_of_fRpMulti_pos mode
    ((isProportionalRegime_iff m α).mp hprop).1 hPrev
    (tendsto_measureReal_fRpMulti_pos_of_ball mode (by positivity : 0 < phi0_MultiBall mode R m / 4)
      hα hR0 hRsucc hprop (tendsto_measureReal_fRpMultiBall_gt_pos mode
        (fun j ↦ (radius_pos_of_bounds hR0 hRsucc j).le) hprop hα hconv hphi))

end

/-! ### Part 4: Canonical Recursive Ball Radii -/

private noncomputable def defaultBallRadiiAux {d : ℕ} (α : Fin (d + 3) → ℝ) : ℕ → ℝ
  | 0 => 2 * (√(α 1) + √(α 0)) + 1
  | k + 1 =>
    if _ : k + 1 < d + 2 then
      2 * defaultBallRadiiAux α k * (√(α ⟨k + 2, by omega⟩) + √(α ⟨k + 1, by omega⟩)) + 1
    else 0

public section

/-- Canonical recursive operator-norm ball radii satisfying the multi-layer admissibility bounds. -/
noncomputable def defaultBallRadii {d : ℕ} (α : Fin (d + 3) → ℝ) : Fin (d + 2) → ℝ :=
  fun l ↦ defaultBallRadiiAux α l.val

/-- Base value `defaultBallRadii α 0 = 2 * (√(α 1) + √(α 0)) + 1`. -/
theorem defaultBallRadii_zero {d : ℕ} (α : Fin (d + 3) → ℝ) :
    defaultBallRadii α 0 = 2 * (√(α 1) + √(α 0)) + 1 := by
  rw [defaultBallRadii]; rfl

/-- Recursive step `defaultBallRadii α i.succ` in terms of `defaultBallRadii α i.castSucc`. -/
theorem defaultBallRadii_succ {d : ℕ} (α : Fin (d + 3) → ℝ) (i : Fin (d + 1)) :
    defaultBallRadii α i.succ =
      2 * defaultBallRadii α i.castSucc * (√(α i.succ.succ) + √(α i.succ.castSucc)) + 1 := by
  rw [defaultBallRadii]; change defaultBallRadiiAux α (i.val + 1) = _
  rw [defaultBallRadiiAux]; simp only [show i.val + 1 < d + 2 by omega, ↓reduceDIte]; rfl

/-- Strict positivity of `defaultBallRadii α j` for every layer `j`. -/
theorem defaultBallRadii_pos {d : ℕ} (α : Fin (d + 3) → ℝ) (j : Fin (d + 2)) :
    0 < defaultBallRadii α j := by
  refine Fin.induction ?_ (fun i hi ↦ ?_) j
  · rw [defaultBallRadii_zero]; linarith [Real.sqrt_nonneg (α 1), Real.sqrt_nonneg (α 0)]
  · rw [defaultBallRadii_succ]
    have := add_nonneg (Real.sqrt_nonneg (α i.succ.succ)) (Real.sqrt_nonneg (α i.succ.castSucc))
    nlinarith

end

end Papers.arxiv_2412_19677
