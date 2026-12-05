module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Balázs Maga, Tamás Schwarcz, "Matroid products via submodular
   coupling", arXiv:2411.02197, https://arxiv.org/abs/2411.02197, DOI:
   https://doi.org/10.19086/aic.2026.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Greedy
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2411_02197.Defs

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Couplings of Submodular and Polymatroid Functions on Infinite Set Algebras

Section 3.5 (`\label{sec:infground}`) of Bérczi, Gehér, Imolay, Lovász, Maga, and Schwarcz,
*Matroid Products via Submodular Coupling* (`arXiv:2411.02197v3`): nonnegative charges via
`AddContent`, layer-cake integration $\hat{\alpha}(f)$ with positivity, partition evaluation,
and conic linearity, rectangle decompositions and Fubini symmetry on
$\mathcal{B}_1 \otimes \mathcal{B}_2$, submodular couplings (Theorem 3.24), nonemptiness of
$\mathrm{bmm}(\varphi)$, and polymatroid couplings (Theorem 3.25, Claims 3.26–3.28).
-/

public section
namespace Papers.arxiv_2411_02197
open Set Function MeasureTheory

/-! ### 1. Nonnegative Charges, Partition Refinements, and Layer-Cake Integration -/

section ChargesAndIntegral
variable {J : Type*} {ℬ : Set (Set J)}

/-- Finitely additive content $\alpha$ on $(J, \mathcal{B})$ with $\alpha(A) \ge 0$. -/
def IsNonnegCharge (ℬ : Set (Set J)) (α : AddContent ℝ ℬ) : Prop := ∀ ⦃A⦄, A ∈ ℬ → 0 ≤ α A
@[simp, grind =] lemma isNonnegCharge_iff {α : AddContent ℝ ℬ} :
    IsNonnegCharge ℬ α ↔ ∀ ⦃A⦄, A ∈ ℬ → 0 ≤ α A := by rfl
lemma IsNonnegCharge.mono (hℬ : IsSetAlgebra ℬ) {α : AddContent ℝ ℬ} (hα : IsNonnegCharge ℬ α)
    {A B : Set J} (hA : A ∈ ℬ) (hB : B ∈ ℬ) (hAB : A ⊆ B) : α A ≤ α B := by
  have hdiff : B \ A ∈ ℬ := hℬ.sdiff_mem hB hA
  have hadd := addContent_union hℬ.isSetRing hA hdiff disjoint_sdiff_self_right (m := α)
  rw [union_sdiff_cancel hAB] at hadd; linarith [hα hdiff]
lemma addContent_inter_add_union (hℬ : IsSetAlgebra ℬ) (α : AddContent ℝ ℬ)
    {A B : Set J} (hA : A ∈ ℬ) (hB : B ∈ ℬ) : α (A ∩ B) + α (A ∪ B) = α A + α B := by
  have hd : Disjoint (A ∩ B) (A \ B) :=
    disjoint_of_subset_left inter_subset_right disjoint_sdiff_self_right
  have ha1 := addContent_union hℬ.isSetRing (hℬ.inter_mem hA hB) (hℬ.sdiff_mem hA hB) hd (m := α)
  have ha2 := addContent_union hℬ.isSetRing hB (hℬ.sdiff_mem hA hB)
    disjoint_sdiff_self_right (m := α)
  rw [inter_union_sdiff A B] at ha1
  rw [show B ∪ (A \ B) = A ∪ B by ext x; by_cases hx : x ∈ B <;> simp [hx]] at ha2; linarith
lemma IsNonnegCharge.union_le (hℬ : IsSetAlgebra ℬ) {α : AddContent ℝ ℬ} (hα : IsNonnegCharge ℬ α)
    {A B : Set J} (hA : A ∈ ℬ) (hB : B ∈ ℬ) : α (A ∪ B) ≤ α A + α B := by
  linarith [addContent_inter_add_union hℬ α hA hB, hα (hℬ.inter_mem hA hB)]
private lemma MeasurablePartition.exists_mem {n : ℕ} (Q : MeasurablePartition ℬ n) (x : J) :
    ∃ i : Fin n, x ∈ Q.parts i := mem_iUnion.mp (Q.iUnion_eq.symm ▸ trivial)
private lemma MeasurablePartition.part_eq {n : ℕ} (Q : MeasurablePartition ℬ n)
    {i j : Fin n} {x : J} (hi : x ∈ Q.parts i) (hj : x ∈ Q.parts j) : i = j := by
  by_contra hne; exact (Q.pairwiseDisjoint hne).le_bot ⟨hi, hj⟩
/-- One-part measurable partition `(J)` of $(J, \mathcal{B})$. -/
def MeasurablePartition.univPart (hℬ : IsSetAlgebra ℬ) : MeasurablePartition ℬ 1 :=
  ⟨fun _ ↦ univ, fun _ ↦ hℬ.univ_mem, fun i j h ↦ absurd (Subsingleton.elim i j) h,
    ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨0, trivial⟩⟩⟩
/-- Two-part measurable partition `(A, J \setminus A)` induced by $A \in \mathcal{B}$. -/
def MeasurablePartition.ofSet (hℬ : IsSetAlgebra ℬ) {A : Set J} (hA : A ∈ ℬ) :
    MeasurablePartition ℬ 2 :=
  ⟨![A, Aᶜ], fun i ↦ by fin_cases i <;> simp [hA, hℬ.compl_mem hA], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact disjoint_compl_right | exact disjoint_compl_left,
    ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr
      ((Classical.em (x ∈ A)).elim (⟨0, ·⟩) (⟨1, ·⟩))⟩⟩
/-- Common refinement of two measurable partitions into `m₁ * m₂` pairwise intersections. -/
def MeasurablePartition.refine (hℬ : IsSetAlgebra ℬ) {m₁ m₂ : ℕ}
    (Q₁ : MeasurablePartition ℬ m₁) (Q₂ : MeasurablePartition ℬ m₂) :
    MeasurablePartition ℬ (m₁ * m₂) :=
  ⟨fun k ↦ Q₁.parts (finProdFinEquiv.symm k).1 ∩ Q₂.parts (finProdFinEquiv.symm k).2,
    fun _ ↦ hℬ.inter_mem (Q₁.parts_mem _) (Q₂.parts_mem _), fun k₁ k₂ hk ↦
      if h1 : (finProdFinEquiv.symm k₁).1 = (finProdFinEquiv.symm k₂).1 then
        (Q₂.pairwiseDisjoint fun h2 ↦
          hk (finProdFinEquiv.symm.injective (Prod.ext h1 h2))).mono
          inter_subset_right inter_subset_right
      else (Q₁.pairwiseDisjoint h1).mono inter_subset_left inter_subset_left, by
    ext x; obtain ⟨i, hi⟩ := Q₁.exists_mem x; obtain ⟨j, hj⟩ := Q₂.exists_mem x
    exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨finProdFinEquiv (i, j), by simp [hi, hj]⟩⟩⟩
/-- Superlevel-set measurability $\{x \in J \mid t \le f(x)\} \in \mathcal{B}$ for all $t > 0$. -/
def IsSetAlgMeasurable (ℬ : Set (Set J)) (f : J → ℝ) : Prop := ∀ t : ℝ, 0 < t → {x | t ≤ f x} ∈ ℬ
@[simp, grind =] lemma isSetAlgMeasurable_iff {f : J → ℝ} :
    IsSetAlgMeasurable ℬ f ↔ ∀ t : ℝ, 0 < t → {x | t ≤ f x} ∈ ℬ := by rfl
/-- Function constant on each part of a finite measurable partition of $(J, \mathcal{B})$. -/
def IsSetAlgSimple (ℬ : Set (Set J)) (f : J → ℝ) : Prop :=
  ∃ (m : ℕ) (Q : MeasurablePartition ℬ m) (v : Fin m → ℝ), ∀ i : Fin m, ∀ x ∈ Q.parts i, f x = v i
lemma isSetAlgSimple_def (ℬ : Set (Set J)) (f : J → ℝ) : IsSetAlgSimple ℬ f ↔
    ∃ (m : ℕ) (Q : MeasurablePartition ℬ m) (v : Fin m → ℝ),
      ∀ i : Fin m, ∀ x ∈ Q.parts i, f x = v i := by rfl
lemma IsSetAlgSimple.smul_add (hℬ : IsSetAlgebra ℬ) (c₁ c₂ : ℝ) {f₁ f₂ : J → ℝ}
    (hf₁ : IsSetAlgSimple ℬ f₁) (hf₂ : IsSetAlgSimple ℬ f₂) :
    IsSetAlgSimple ℬ (c₁ • f₁ + c₂ • f₂) := by
  rcases hf₁, hf₂ with ⟨⟨m₁, Q₁, v₁, hv₁⟩, ⟨m₂, Q₂, v₂, hv₂⟩⟩
  exact ⟨m₁ * m₂, Q₁.refine hℬ Q₂,
    fun k ↦ c₁ * v₁ (finProdFinEquiv.symm k).1 + c₂ * v₂ (finProdFinEquiv.symm k).2,
    fun _ x hx ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hv₁ _ x hx.1, hv₂ _ x hx.2]⟩
lemma IsSetAlgSimple.add (hℬ : IsSetAlgebra ℬ) {f₁ f₂ : J → ℝ}
    (hf₁ : IsSetAlgSimple ℬ f₁) (hf₂ : IsSetAlgSimple ℬ f₂) :
    IsSetAlgSimple ℬ (f₁ + f₂) := by simpa using hf₁.smul_add hℬ 1 1 hf₂
lemma IsSetAlgSimple.isSetAlgMeasurable (hℬ : IsSetAlgebra ℬ) {f : J → ℝ}
    (hf : IsSetAlgSimple ℬ f) : IsSetAlgMeasurable ℬ f := by
  classical
  rcases hf with ⟨m, Q, v, hv⟩; intro t _
  rw [show {x : J | t ≤ f x} = ⋃ i ∈ Finset.univ.filter (t ≤ v ·), Q.parts i by
    ext x; obtain ⟨i, hxi⟩ := Q.exists_mem x; simp only [mem_ofPred_eq, mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ht ↦ ⟨i, hv i x hxi ▸ ht, hxi⟩, fun ⟨j, htv, hxj⟩ ↦ hv j x hxj ▸ htv⟩]
  exact hℬ.biUnion_mem _ fun i _ ↦ Q.parts_mem i
lemma IsSetAlgSimple.exists_le {f : J → ℝ} (hf : IsSetAlgSimple ℬ f) : ∃ M : ℝ, ∀ x, f x ≤ M := by
  rcases hf with ⟨m, Q, v, hv⟩; refine ⟨∑ i : Fin m, |v i|, fun x ↦ ?_⟩
  obtain ⟨i, hxi⟩ := Q.exists_mem x; exact (hv i x hxi).trans_le ((le_abs_self (v i)).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)))
/-- Layer-cake integral $\hat{\alpha}(f) = \int_0^\infty \alpha(\{t \le f\})\,\mathrm{d}t$. -/
noncomputable def chargeIntegral (α : AddContent ℝ ℬ) (f : J → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), α {x | t ≤ f x}
lemma chargeIntegral_def (α : AddContent ℝ ℬ) (f : J → ℝ) :
    chargeIntegral α f = ∫ t in Ioi (0 : ℝ), α {x | t ≤ f x} := by rfl
private lemma integrableOn_superlevel (hℬ : IsSetAlgebra ℬ) {α : AddContent ℝ ℬ}
    (hα : IsNonnegCharge ℬ α) {f : J → ℝ} (hf : IsSetAlgMeasurable ℬ f)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x : J, f x ≤ M) :
    IntegrableOn (fun t : ℝ ↦ α {x : J | t ≤ f x}) (Ioi (0 : ℝ)) volume := by
  let g (t : ℝ) : ℝ := if 0 < t then α {x | t ≤ f x} else α univ
  have hanti : AntitoneOn g (Icc 0 M) := fun t₁ _ t₂ _ h12 ↦ by
    if hp2 : 0 < t₂ then
      if hp1 : 0 < t₁ then
        simpa [g, hp1, hp2] using hα.mono hℬ (hf t₂ hp2) (hf t₁ hp1) fun _ hx ↦ h12.trans hx
      else simpa [g, hp1, hp2] using hα.mono hℬ (hf t₂ hp2) hℬ.univ_mem (subset_univ _)
    else simp [g, show ¬ 0 < t₁ from fun h ↦ hp2 (h.trans_le h12), hp2]
  rw [← Ioc_union_Ioi_eq_Ioi hM]
  exact (((hanti.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
    (fun t ht ↦ by simp [g, ht.1]) measurableSet_Ioc).union
    ((integrableOn_zero (s := Ioi M) (μ := volume)).congr_fun (fun t ht ↦ by
      rw [show {x : J | t ≤ f x} = ∅ by ext x; exact iff_false_intro (not_le_of_gt
        ((hbdd x).trans_lt ht)), addContent_empty]) measurableSet_Ioi)
lemma chargeIntegral_nonneg {α : AddContent ℝ ℬ} (hα : IsNonnegCharge ℬ α)
    {f : J → ℝ} (hf : IsSetAlgMeasurable ℬ f) : 0 ≤ chargeIntegral α f :=
  setIntegral_nonneg measurableSet_Ioi fun t ht ↦ hα (hf t ht)
/-- Positivity (monotonicity) of $\hat{\alpha}$ on bounded $\mathcal{B}$-measurable functions. -/
theorem chargeIntegral_mono (hℬ : IsSetAlgebra ℬ) {α : AddContent ℝ ℬ}
    (hα : IsNonnegCharge ℬ α) {f g : J → ℝ} (hf : IsSetAlgMeasurable ℬ f)
    (hg : IsSetAlgMeasurable ℬ g) (hbdd : ∃ M : ℝ, ∀ x : J, g x ≤ M) (hfg : ∀ x : J, f x ≤ g x) :
    chargeIntegral α f ≤ chargeIntegral α g := by
  rcases hbdd with ⟨M₀, hM₀⟩; let hbg (x : J) := (hM₀ x).trans (le_max_left M₀ 0)
  exact setIntegral_mono_on
    (integrableOn_superlevel hℬ hα hf (le_max_right M₀ 0) fun x ↦ (hfg x).trans (hbg x))
    (integrableOn_superlevel hℬ hα hg (le_max_right M₀ 0) hbg) measurableSet_Ioi fun t ht ↦
    hα.mono hℬ (hf t ht) (hg t ht) fun _ hx ↦ hx.trans (hfg _)
private lemma chargeIntegral_simple_le (hℬ : IsSetAlgebra ℬ) {α : AddContent ℝ ℬ}
    (hα : IsNonnegCharge ℬ α) {f g : J → ℝ} (hf : IsSetAlgSimple ℬ f) (hg : IsSetAlgSimple ℬ g)
    (hfg : ∀ x, f x ≤ g x) : chargeIntegral α f ≤ chargeIntegral α g :=
  chargeIntegral_mono hℬ hα (hf.isSetAlgMeasurable hℬ) (hg.isSetAlgMeasurable hℬ) hg.exists_le hfg
private lemma setIntegral_finset_sum_real {ι : Type*} (s : Finset ι) {A : Set ℝ}
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, IntegrableOn (g i) A volume) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, g i t) A volume ∧
      (∫ t in A, ∑ i ∈ s, g i t) = ∑ i ∈ s, ∫ t in A, g i t := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨integrableOn_zero, by simp⟩
  | insert a s ha ih =>
    rcases ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) with ⟨hs_int, hs_eq⟩
    have ha_int := hg a (Finset.mem_insert_self a s); simp_rw [Finset.sum_insert ha]
    exact ⟨(ha_int.add hs_int).congr_fun_ae (.of_forall fun t ↦ Pi.add_apply _ _ t),
      by rw [integral_add ha_int hs_int, hs_eq]⟩
/-- Evaluation of $\hat{\alpha}(f)$ for a nonnegative $\mathcal{B}$-simple function. -/
theorem chargeIntegral_partition (hℬ : IsSetAlgebra ℬ) (α : AddContent ℝ ℬ) {m : ℕ}
    (Q : MeasurablePartition ℬ m) {f : J → ℝ} {v : Fin m → ℝ}
    (hv_nn : ∀ i, 0 ≤ v i) (hfv : ∀ i, ∀ x ∈ Q.parts i, f x = v i) :
    chargeIntegral α f = ∑ i : Fin m, α (Q.parts i) * v i := by
  classical
  rw [chargeIntegral_def]
  have hcongr : ∀ t ∈ Ioi (0 : ℝ), α {x : J | t ≤ f x} =
      ∑ i : Fin m, (Ioc (0 : ℝ) (v i)).indicator (fun _ ↦ α (Q.parts i)) t := fun t ht ↦ by
    rw [show {x : J | t ≤ f x} = ⋃ i ∈ Finset.univ.filter (t ≤ v ·), Q.parts i by
        ext x; obtain ⟨i, hxi⟩ := Q.exists_mem x; simp only [mem_ofPred_eq, mem_iUnion,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun htf ↦ ⟨i, hfv i x hxi ▸ htf, hxi⟩, fun ⟨j, htv, hxj⟩ ↦ hfv j x hxj ▸ htv⟩,
      addContent_biUnion_eq hℬ.isSetRing (fun i _ ↦ Q.parts_mem i)
        (fun _ _ _ _ hij ↦ Q.pairwiseDisjoint hij), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with htv
    · rw [indicator_of_mem (mem_Ioc.mpr ⟨mem_Ioi.mp ht, htv⟩)]
    · rw [indicator_of_notMem (mt mem_Ioc.mp fun h ↦ htv h.2)]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, (setIntegral_finset_sum_real _ fun i _ ↦
    ((integrable_indicator_iff measurableSet_Ioc).mpr <|
      integrableOn_const (hs := Real.volume_Ioc ▸ ENNReal.ofReal_ne_top)).integrableOn).2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
    setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (hv_nn i), mul_comm]
private lemma nonneg_vals_on {m : ℕ} (Q : MeasurablePartition ℬ m) {f : J → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) {v : Fin m → ℝ} (hv : ∀ i, ∀ x ∈ Q.parts i, f x = v i) :
    ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ i, ∀ x ∈ Q.parts i, f x = w i := by
  classical
  refine ⟨fun i ↦ if (Q.parts i).Nonempty then v i else 0, fun i ↦ ?_, fun i x hx ↦ ?_⟩ <;>
    dsimp only <;> split_ifs with h
  exacts [let ⟨x, hx⟩ := h; (hf_nn x).trans_eq (hv i x hx), le_rfl, hv i x hx, absurd ⟨x, hx⟩ h]
/-- Conic linearity of $\hat{\alpha}$ on nonnegative $\mathcal{B}$-simple functions. -/
theorem chargeIntegral_linear (hℬ : IsSetAlgebra ℬ) (α : AddContent ℝ ℬ) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {f₁ f₂ : J → ℝ} (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₂_nn : ∀ x, 0 ≤ f₂ x) (hf₁ : IsSetAlgSimple ℬ f₁) (hf₂ : IsSetAlgSimple ℬ f₂) :
    chargeIntegral α (c₁ • f₁ + c₂ • f₂) =
      c₁ * chargeIntegral α f₁ + c₂ * chargeIntegral α f₂ := by
  rcases hf₁, hf₂ with ⟨⟨m₁, Q₁, v₁, hv₁⟩, ⟨m₂, Q₂, v₂, hv₂⟩⟩
  let Q := Q₁.refine hℬ Q₂
  obtain ⟨w₁, hw₁, h1⟩ := nonneg_vals_on Q hf₁_nn fun k x hx ↦ hv₁ _ x hx.1
  obtain ⟨w₂, hw₂, h2⟩ := nonneg_vals_on Q hf₂_nn fun k x hx ↦ hv₂ _ x hx.2
  rw [chargeIntegral_partition hℬ α Q
      (fun k ↦ add_nonneg (mul_nonneg hc₁ (hw₁ k)) (mul_nonneg hc₂ (hw₂ k)))
      (fun k x hx ↦ by simp [h1 k x hx, h2 k x hx]),
    chargeIntegral_partition hℬ α Q hw₁ h1, chargeIntegral_partition hℬ α Q hw₂ h2,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma chargeIntegral_add_simple (hℬ : IsSetAlgebra ℬ) (α : AddContent ℝ ℬ)
    {f₁ f₂ : J → ℝ} (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (hf₁ : IsSetAlgSimple ℬ f₁) (hf₂ : IsSetAlgSimple ℬ f₂) :
    chargeIntegral α (f₁ + f₂) = chargeIntegral α f₁ + chargeIntegral α f₂ := by
  simpa using chargeIntegral_linear hℬ α zero_le_one zero_le_one hf₁_nn hf₂_nn hf₁ hf₂
end ChargesAndIntegral
/-! ### 2. Product Set Algebra Structure, Slice Simplicity, and Fubini Symmetry -/
section ProductAlgebraAndFubini
variable {J₁ J₂ : Type*} {ℬ₁ : Set (Set J₁)} {ℬ₂ : Set (Set J₂)}
private lemma swap_preimage_mem_prodSetAlgebra {Z : Set (J₁ × J₂)}
    (hZ : Z ∈ prodSetAlgebra ℬ₁ ℬ₂) : Prod.swap ⁻¹' Z ∈ prodSetAlgebra ℬ₂ ℬ₁ := by
  rw [prodSetAlgebra_def] at hZ
  induction hZ using generateSetAlgebra_induction with
  | base u hu =>
    rcases hu with ⟨X₁, hX₁, rfl⟩ | ⟨X₂, hX₂, rfl⟩
    · rw [show Prod.swap ⁻¹' (X₁ ×ˢ (univ : Set J₂)) = univ ×ˢ X₁ by ext ⟨y, x⟩; simp,
        prodSetAlgebra_def]; exact self_subset_generateSetAlgebra (Or.inr ⟨X₁, hX₁, rfl⟩)
    · rw [show Prod.swap ⁻¹' ((univ : Set J₁) ×ˢ X₂) = X₂ ×ˢ univ by ext ⟨y, x⟩; simp,
        prodSetAlgebra_def]; exact self_subset_generateSetAlgebra (Or.inl ⟨X₂, hX₂, rfl⟩)
  | empty => exact (isSetAlgebra_prodSetAlgebra ℬ₂ ℬ₁).empty_mem
  | compl _ _ ih => exact (isSetAlgebra_prodSetAlgebra ℬ₂ ℬ₁).compl_mem ih
  | union _ _ _ _ ihu ihv => exact (isSetAlgebra_prodSetAlgebra ℬ₂ ℬ₁).union_mem ihu ihv
private lemma ySlice_eq_xSlice_swap (Z : Set (J₁ × J₂)) (y : J₂) :
    ySlice Z y = xSlice (Prod.swap ⁻¹' Z) y := by ext x; simp
private lemma exists_grid_of_mem_prodSetAlgebra (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    {Z : Set (J₁ × J₂)} (hZ : Z ∈ prodSetAlgebra ℬ₁ ℬ₂) :
    ∃ (m₁ m₂ : ℕ) (Q₁ : MeasurablePartition ℬ₁ m₁) (Q₂ : MeasurablePartition ℬ₂ m₂)
      (S : Finset (Fin m₁ × Fin m₂)), Z = ⋃ p ∈ S, Q₁.parts p.1 ×ˢ Q₂.parts p.2 := by
  rw [prodSetAlgebra_def] at hZ
  induction hZ using generateSetAlgebra_induction with
  | base u hu =>
    rcases hu with ⟨X₁, hX₁, rfl⟩ | ⟨X₂, hX₂, rfl⟩
    · exact ⟨2, 1, .ofSet h₁ hX₁, .univPart h₂, {(0, 0)},
        by ext ⟨x, y⟩; simp [MeasurablePartition.ofSet, MeasurablePartition.univPart]⟩
    · exact ⟨1, 2, .univPart h₁, .ofSet h₂ hX₂, {(0, 0)},
        by ext ⟨x, y⟩; simp [MeasurablePartition.ofSet, MeasurablePartition.univPart]⟩
  | empty => exact ⟨1, 1, .univPart h₁, .univPart h₂, ∅, by simp⟩
  | compl u _ ih =>
    rcases ih with ⟨m₁, m₂, Q₁, Q₂, S, rfl⟩; refine ⟨m₁, m₂, Q₁, Q₂, Sᶜ, ?_⟩; ext ⟨x, y⟩
    obtain ⟨i, hxi⟩ := Q₁.exists_mem x; obtain ⟨j, hyj⟩ := Q₂.exists_mem y
    simp only [mem_compl_iff, mem_iUnion, mem_prod, Finset.mem_compl]
    refine ⟨fun hnot ↦ ⟨(i, j), fun hS ↦ hnot ⟨(i, j), hS, hxi, hyj⟩, hxi, hyj⟩, ?_⟩
    rintro ⟨⟨i', j'⟩, hnS, hxi', hyj'⟩ ⟨⟨i'', j''⟩, hS, hxi'', hyj''⟩
    dsimp only at hxi' hyj' hxi'' hyj''
    exact hnS (by rwa [Q₁.part_eq hxi' hxi, Q₂.part_eq hyj' hyj,
      ← Q₁.part_eq hxi'' hxi, ← Q₂.part_eq hyj'' hyj])
  | union u v _ _ ihu ihv =>
    rcases ihu, ihv with ⟨⟨m₁, m₂, Q₁, Q₂, Su, rfl⟩, ⟨n₁, n₂, R₁, R₂, Sv, rfl⟩⟩
    let P₁ := Q₁.refine h₁ R₁; let P₂ := Q₂.refine h₂ R₂
    let T : Finset (Fin (m₁ * n₁) × Fin (m₂ * n₂)) := Finset.univ.filter fun q ↦
      ((finProdFinEquiv.symm q.1).1, (finProdFinEquiv.symm q.2).1) ∈ Su ∨
        ((finProdFinEquiv.symm q.1).2, (finProdFinEquiv.symm q.2).2) ∈ Sv
    refine ⟨m₁ * n₁, m₂ * n₂, P₁, P₂, T, ?_⟩; ext ⟨x, y⟩
    obtain ⟨a, hxa⟩ := P₁.exists_mem x; obtain ⟨b, hyb⟩ := P₂.exists_mem y
    simp only [mem_union, mem_iUnion, mem_prod, T, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ?_, fun ⟨⟨a', b'⟩, hor, hxa', hyb'⟩ ↦ ?_⟩
    · rcases h with ⟨⟨i, j⟩, hSu, hxi, hyj⟩ | ⟨⟨i, j⟩, hSv, hxi, hyj⟩ <;> dsimp only at hxi hyj
      exacts [⟨(a, b), Or.inl (by rwa [Q₁.part_eq hxa.1 hxi, Q₂.part_eq hyb.1 hyj]), hxa, hyb⟩,
        ⟨(a, b), Or.inr (by rwa [R₁.part_eq hxa.2 hxi, R₂.part_eq hyb.2 hyj]), hxa, hyb⟩]
    · dsimp only at hxa' hyb' hor; rw [P₁.part_eq hxa' hxa, P₂.part_eq hyb' hyb] at hor
      exact hor.elim (Or.inl ⟨_, ·, hxa.1, hyb.1⟩) (Or.inr ⟨_, ·, hxa.2, hyb.2⟩)
private lemma xSlice_grid_eq {m₁ m₂ : ℕ} (Q₁ : MeasurablePartition ℬ₁ m₁)
    (Q₂ : MeasurablePartition ℬ₂ m₂) (S : Finset (Fin m₁ × Fin m₂))
    {i : Fin m₁} {x : J₁} (hxi : x ∈ Q₁.parts i) :
    xSlice (⋃ p ∈ S, Q₁.parts p.1 ×ˢ Q₂.parts p.2) x =
      ⋃ j ∈ Finset.univ.filter (fun j ↦ (i, j) ∈ S), Q₂.parts j := by
  ext y; simp only [mem_xSlice_iff, mem_iUnion, mem_prod, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨⟨i', j⟩, hS, hxi', hyj⟩ ↦ ⟨j, Q₁.part_eq (by exact hxi') hxi ▸ hS, hyj⟩,
    fun ⟨j, hS, hyj⟩ ↦ ⟨(i, j), hS, hxi, hyj⟩⟩
/-- Every $Z \in \mathcal{B}_1 \otimes \mathcal{B}_2$ is a finite union of rectangles. -/
theorem exists_rect_union_of_mem_prodSetAlgebra (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    {Z : Set (J₁ × J₂)} (hZ : Z ∈ prodSetAlgebra ℬ₁ ℬ₂) :
    ∃ (n : ℕ) (A : Fin n → Set J₁) (B : Fin n → Set J₂),
      (∀ i, A i ∈ ℬ₁) ∧ (∀ i, B i ∈ ℬ₂) ∧ Z = ⋃ i, A i ×ˢ B i := by
  obtain ⟨m₁, m₂, Q₁, Q₂, S, rfl⟩ := exists_grid_of_mem_prodSetAlgebra h₁ h₂ hZ
  let e : Fin S.card ≃ ↥S := S.equivFin.symm
  refine ⟨S.card, (fun k ↦ Q₁.parts (e k).1.1), (fun k ↦ Q₂.parts (e k).1.2),
    (fun _ ↦ Q₁.parts_mem _), (fun _ ↦ Q₂.parts_mem _), ?_⟩
  ext p; simp only [mem_iUnion]; exact ⟨fun ⟨q, hqS, hp⟩ ↦ ⟨e.symm ⟨q, hqS⟩, by simpa using hp⟩,
    fun ⟨k, hp⟩ ↦ ⟨(e k).1, (e k).2, hp⟩⟩
lemma xSlice_mem_of_mem_prodSetAlgebra (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    {Z : Set (J₁ × J₂)} (hZ : Z ∈ prodSetAlgebra ℬ₁ ℬ₂) (x : J₁) : xSlice Z x ∈ ℬ₂ := by
  classical
  obtain ⟨n, A, B, _, hB, rfl⟩ := exists_rect_union_of_mem_prodSetAlgebra h₁ h₂ hZ
  rw [show xSlice (⋃ i, A i ×ˢ B i) x = ⋃ i ∈ Finset.univ.filter (x ∈ A ·), B i by ext y; simp]
  exact h₂.biUnion_mem _ fun i _ ↦ hB i
lemma ySlice_mem_of_mem_prodSetAlgebra (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    {Z : Set (J₁ × J₂)} (hZ : Z ∈ prodSetAlgebra ℬ₁ ℬ₂) (y : J₂) : ySlice Z y ∈ ℬ₁ :=
  ySlice_eq_xSlice_swap Z y ▸
    xSlice_mem_of_mem_prodSetAlgebra h₂ h₁ (swap_preimage_mem_prodSetAlgebra hZ) y
lemma isSetAlgSimple_xSlice (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    (ψ₂ : Set J₂ → ℝ) {Z : Set (J₁ × J₂)} (hZ : Z ∈ prodSetAlgebra ℬ₁ ℬ₂) :
    IsSetAlgSimple ℬ₁ (fun x ↦ ψ₂ (xSlice Z x)) := by
  obtain ⟨m₁, _, Q₁, Q₂, S, rfl⟩ := exists_grid_of_mem_prodSetAlgebra h₁ h₂ hZ
  exact ⟨m₁, Q₁, fun i ↦ ψ₂ (⋃ j ∈ Finset.univ.filter (fun j ↦ (i, j) ∈ S), Q₂.parts j),
    fun _ _ hxi ↦ congrArg ψ₂ (xSlice_grid_eq Q₁ Q₂ S hxi)⟩
lemma isSetAlgSimple_ySlice (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    (ψ₁ : Set J₁ → ℝ) {Z : Set (J₁ × J₂)} (hZ : Z ∈ prodSetAlgebra ℬ₁ ℬ₂) :
    IsSetAlgSimple ℬ₂ (fun y ↦ ψ₁ (ySlice Z y)) := by
  simp_rw [ySlice_eq_xSlice_swap]
  exact isSetAlgSimple_xSlice h₂ h₁ ψ₁ (swap_preimage_mem_prodSetAlgebra hZ)
private lemma chargeIntegral_xSlice_grid (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    (α₁ : AddContent ℝ ℬ₁) {α₂ : AddContent ℝ ℬ₂} (hα₂ : IsNonnegCharge ℬ₂ α₂) {m₁ m₂ : ℕ}
    (Q₁ : MeasurablePartition ℬ₁ m₁) (Q₂ : MeasurablePartition ℬ₂ m₂)
    (S : Finset (Fin m₁ × Fin m₂)) :
    chargeIntegral α₁ (fun x ↦ α₂ (xSlice (⋃ p ∈ S, Q₁.parts p.1 ×ˢ Q₂.parts p.2) x)) =
      ∑ i : Fin m₁, ∑ j : Fin m₂,
        if (i, j) ∈ S then α₁ (Q₁.parts i) * α₂ (Q₂.parts j) else 0 := by
  rw [chargeIntegral_partition h₁ α₁ Q₁ (fun _ ↦ hα₂ (h₂.biUnion_mem _ fun _ _ ↦ Q₂.parts_mem _))
    (fun _ _ hxi ↦ congrArg α₂ (xSlice_grid_eq Q₁ Q₂ S hxi))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [addContent_biUnion_eq h₂.isSetRing (fun j _ ↦ Q₂.parts_mem j)
    (fun _ _ _ _ hjk ↦ Q₂.pairwiseDisjoint hjk), Finset.sum_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
/-- Fubini symmetry for nonnegative charges on $\mathcal{B}_1 \otimes \mathcal{B}_2$. -/
theorem chargeIntegral_slice_comm (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    {α₁ : AddContent ℝ ℬ₁} {α₂ : AddContent ℝ ℬ₂} (hα₁ : IsNonnegCharge ℬ₁ α₁)
    (hα₂ : IsNonnegCharge ℬ₂ α₂) {Z : Set (J₁ × J₂)} (hZ : Z ∈ prodSetAlgebra ℬ₁ ℬ₂) :
    chargeIntegral α₁ (fun x ↦ α₂ (xSlice Z x)) =
      chargeIntegral α₂ (fun y ↦ α₁ (ySlice Z y)) := by
  obtain ⟨m₁, m₂, Q₁, Q₂, S, rfl⟩ := exists_grid_of_mem_prodSetAlgebra h₁ h₂ hZ
  let S' : Finset (Fin m₂ × Fin m₁) := S.map ⟨Prod.swap, Prod.swap_injective⟩
  have hswap : Prod.swap ⁻¹' (⋃ p ∈ S, Q₁.parts p.1 ×ˢ Q₂.parts p.2) =
      ⋃ q ∈ S', Q₂.parts q.1 ×ˢ Q₁.parts q.2 := by
    ext ⟨y, x⟩; simp only [mem_preimage, Prod.swap_prod_mk, mem_iUnion, mem_prod, S',
      Finset.mem_map]
    exact ⟨fun ⟨⟨i, j⟩, hS, hx, hy⟩ ↦ ⟨(j, i), ⟨(i, j), hS, rfl⟩, hy, hx⟩,
      fun ⟨_, ⟨⟨i, j⟩, hS, rfl⟩, hy, hx⟩ ↦ ⟨(i, j), hS, hx, hy⟩⟩
  simp_rw [ySlice_eq_xSlice_swap, hswap]
  rw [chargeIntegral_xSlice_grid h₁ h₂ α₁ hα₂ Q₁ Q₂ S,
    chargeIntegral_xSlice_grid h₂ h₁ α₂ hα₁ Q₂ Q₁ S', Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : (j, i) ∈ S' ↔ (i, j) ∈ S := ⟨fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨⟨a, b⟩, hab, heq⟩; cases heq; exact hab,
    fun h ↦ Finset.mem_map.mpr ⟨(i, j), h, rfl⟩⟩
  by_cases hij : (i, j) ∈ S <;> simp [hij, hmem, mul_comm]
end ProductAlgebraAndFubini
/-! ### 3. Submodular Couplings on Set Algebras -/
section SubmodularCoupling
variable {J₁ J₂ : Type*} {ℬ₁ : Set (Set J₁)} {ℬ₂ : Set (Set J₂)}
/-- Submodular coupling candidate on $\mathcal{B}_1 \otimes \mathcal{B}_2$. -/
noncomputable def infSubmodCouplingB (φ₁ : Set J₁ → ℝ) (φ₂ : Set J₂ → ℝ) (α₁ : AddContent ℝ ℬ₁)
    (α₂ : AddContent ℝ ℬ₂) (Z : Set (J₁ × J₂)) : ℝ :=
  chargeIntegral α₁ (fun x ↦ φ₂ (xSlice Z x)) + chargeIntegral α₂ (fun y ↦ φ₁ (ySlice Z y)) -
    chargeIntegral α₁ (fun x ↦ α₂ (xSlice Z x))
lemma infSubmodCouplingB_def (φ₁ : Set J₁ → ℝ) (φ₂ : Set J₂ → ℝ) (α₁ : AddContent ℝ ℬ₁)
    (α₂ : AddContent ℝ ℬ₂) (Z : Set (J₁ × J₂)) : infSubmodCouplingB φ₁ φ₂ α₁ α₂ Z =
      chargeIntegral α₁ (fun x ↦ φ₂ (xSlice Z x)) + chargeIntegral α₂ (fun y ↦ φ₁ (ySlice Z y)) -
        chargeIntegral α₁ (fun x ↦ α₂ (xSlice Z x)) := by rfl
private lemma chargeIntegral_xSlice_prod (h₁ : IsSetAlgebra ℬ₁) (α₁ : AddContent ℝ ℬ₁)
    {ψ₂ : Set J₂ → ℝ} (hψ₂0 : ψ₂ ∅ = 0) {Y₁ : Set J₁} (hY₁ : Y₁ ∈ ℬ₁)
    {Y₂ : Set J₂} (hψ₂Y₂ : 0 ≤ ψ₂ Y₂) :
    chargeIntegral α₁ (fun x ↦ ψ₂ (xSlice (Y₁ ×ˢ Y₂) x)) = α₁ Y₁ * ψ₂ Y₂ := by
  rw [chargeIntegral_partition h₁ α₁ (.ofSet h₁ hY₁) (v := ![ψ₂ Y₂, 0])
    (fun i ↦ by fin_cases i <;> simp [hψ₂Y₂]) fun i x hx ↦ by
      fin_cases i
      · change x ∈ Y₁ at hx; rw [xSlice_prod_of_mem hx]; rfl
      · change x ∉ Y₁ at hx; rw [xSlice_prod_of_notMem hx, hψ₂0]; rfl]
  simp [MeasurablePartition.ofSet]
private lemma chargeIntegral_ySlice_prod (h₂ : IsSetAlgebra ℬ₂) (α₂ : AddContent ℝ ℬ₂)
    {ψ₁ : Set J₁ → ℝ} (hψ₁0 : ψ₁ ∅ = 0) {Y₁ : Set J₁} (hψ₁Y₁ : 0 ≤ ψ₁ Y₁)
    {Y₂ : Set J₂} (hY₂ : Y₂ ∈ ℬ₂) :
    chargeIntegral α₂ (fun y ↦ ψ₁ (ySlice (Y₁ ×ˢ Y₂) y)) = α₂ Y₂ * ψ₁ Y₁ := by
  simp_rw [ySlice_eq_xSlice_swap,
    show Prod.swap ⁻¹' (Y₁ ×ˢ Y₂) = Y₂ ×ˢ Y₁ by ext ⟨y, x⟩; simp]
  exact chargeIntegral_xSlice_prod h₂ α₂ hψ₁0 hY₂ hψ₁Y₁
lemma infSubmodCouplingB_prod (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    {φ₁ : Set J₁ → ℝ} {φ₂ : Set J₂ → ℝ} (hφ₁0 : φ₁ ∅ = 0) (hφ₂0 : φ₂ ∅ = 0)
    (α₁ : AddContent ℝ ℬ₁) {α₂ : AddContent ℝ ℬ₂} (hα₂ : IsNonnegCharge ℬ₂ α₂)
    {Y₁ : Set J₁} {Y₂ : Set J₂} (hY₁ : Y₁ ∈ ℬ₁) (hY₂ : Y₂ ∈ ℬ₂)
    (hφ₁Y₁ : 0 ≤ φ₁ Y₁) (hφ₂Y₂ : 0 ≤ φ₂ Y₂) : infSubmodCouplingB φ₁ φ₂ α₁ α₂ (Y₁ ×ˢ Y₂) =
      φ₁ Y₁ * φ₂ Y₂ - (φ₁ Y₁ - α₁ Y₁) * (φ₂ Y₂ - α₂ Y₂) := by
  rw [infSubmodCouplingB_def, chargeIntegral_xSlice_prod h₁ α₁ hφ₂0 hY₁ hφ₂Y₂,
    chargeIntegral_ySlice_prod h₂ α₂ hφ₁0 hφ₁Y₁ hY₂,
    chargeIntegral_xSlice_prod h₁ α₁ addContent_empty hY₁ (hα₂ hY₂)]; ring
private lemma chargeIntegral_xSlice_submodular (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    {ψ : Set J₂ → ℝ} (hψ_nn : ∀ ⦃X⦄, X ∈ ℬ₂ → 0 ≤ ψ X) (hψ_sub : IsSetAlgSubmodular ℬ₂ ψ)
    {α₁ : AddContent ℝ ℬ₁} (hα₁ : IsNonnegCharge ℬ₁ α₁)
    {Z₁ Z₂ : Set (J₁ × J₂)} (hZ₁ : Z₁ ∈ prodSetAlgebra ℬ₁ ℬ₂) (hZ₂ : Z₂ ∈ prodSetAlgebra ℬ₁ ℬ₂) :
    chargeIntegral α₁ (fun x ↦ ψ (xSlice (Z₁ ∩ Z₂) x)) +
      chargeIntegral α₁ (fun x ↦ ψ (xSlice (Z₁ ∪ Z₂) x)) ≤
      chargeIntegral α₁ (fun x ↦ ψ (xSlice Z₁ x)) +
        chargeIntegral α₁ (fun x ↦ ψ (xSlice Z₂ x)) := by
  have hZ_i := (isSetAlgebra_prodSetAlgebra ℬ₁ ℬ₂).inter_mem hZ₁ hZ₂
  have hZ_u := (isSetAlgebra_prodSetAlgebra ℬ₁ ℬ₂).union_mem hZ₁ hZ₂
  let xm := @xSlice_mem_of_mem_prodSetAlgebra _ _ _ _ h₁ h₂
  let xs := @isSetAlgSimple_xSlice _ _ _ _ h₁ h₂ ψ
  rw [← chargeIntegral_add_simple h₁ α₁ (fun x ↦ hψ_nn (xm hZ_i x))
      (fun x ↦ hψ_nn (xm hZ_u x)) (xs hZ_i) (xs hZ_u),
    ← chargeIntegral_add_simple h₁ α₁ (fun x ↦ hψ_nn (xm hZ₁ x))
      (fun x ↦ hψ_nn (xm hZ₂ x)) (xs hZ₁) (xs hZ₂)]
  refine chargeIntegral_simple_le h₁ hα₁ ((xs hZ_i).add h₁ (xs hZ_u))
    ((xs hZ₁).add h₁ (xs hZ₂)) fun x ↦ ?_
  simp only [Pi.add_apply, xSlice_inter, xSlice_union]
  exact isSetAlgSubmodular_iff.mp hψ_sub (xm hZ₁ x) (xm hZ₂ x)
/-- Submodular coupling theorem on set algebras: `infSubmodCouplingB` is a submodular coupling. -/
theorem infSubmodCouplingB_isSubmodular_and_coupling (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    {φ₁ : Set J₁ → ℝ} {φ₂ : Set J₂ → ℝ} (hφ₁_nn : ∀ ⦃X⦄, X ∈ ℬ₁ → 0 ≤ φ₁ X)
    (hφ₂_nn : ∀ ⦃X⦄, X ∈ ℬ₂ → 0 ≤ φ₂ X) (hφ₁0 : φ₁ ∅ = 0) (hφ₂0 : φ₂ ∅ = 0)
    (hφ₁_sub : IsSetAlgSubmodular ℬ₁ φ₁) (hφ₂_sub : IsSetAlgSubmodular ℬ₂ φ₂)
    {α₁ : AddContent ℝ ℬ₁} {α₂ : AddContent ℝ ℬ₂} (hα₁ : IsNonnegCharge ℬ₁ α₁)
    (hα₂ : IsNonnegCharge ℬ₂ α₂) (hα₁_univ : α₁ univ = φ₁ univ) (hα₂_univ : α₂ univ = φ₂ univ) :
    IsSetAlgSubmodular (prodSetAlgebra ℬ₁ ℬ₂) (infSubmodCouplingB φ₁ φ₂ α₁ α₂) ∧
      IsSetAlgCoupling ℬ₁ ℬ₂ (infSubmodCouplingB φ₁ φ₂ α₁ α₂) φ₁ φ₂ := by
  refine ⟨isSetAlgSubmodular_iff.mpr fun Z₁ Z₂ hZ₁ hZ₂ ↦ ?_,
    isSetAlgCoupling_iff.mpr ⟨fun X₁ hX₁ ↦ ?_, fun X₂ hX₂ ↦ ?_⟩⟩
  · have hx_sub := chargeIntegral_xSlice_submodular h₁ h₂ hφ₂_nn hφ₂_sub hα₁ hZ₁ hZ₂
    have hy_sub := chargeIntegral_xSlice_submodular h₂ h₁ hφ₁_nn hφ₁_sub hα₂
      (swap_preimage_mem_prodSetAlgebra hZ₁) (swap_preimage_mem_prodSetAlgebra hZ₂)
    simp_rw [show Prod.swap ⁻¹' Z₁ ∩ Prod.swap ⁻¹' Z₂ = Prod.swap ⁻¹' (Z₁ ∩ Z₂) from rfl,
      show Prod.swap ⁻¹' Z₁ ∪ Prod.swap ⁻¹' Z₂ = Prod.swap ⁻¹' (Z₁ ∪ Z₂) from rfl,
      ← ySlice_eq_xSlice_swap] at hy_sub
    have hZ_i := (isSetAlgebra_prodSetAlgebra ℬ₁ ℬ₂).inter_mem hZ₁ hZ₂
    have hZ_u := (isSetAlgebra_prodSetAlgebra ℬ₁ ℬ₂).union_mem hZ₁ hZ₂
    let xm := @xSlice_mem_of_mem_prodSetAlgebra _ _ _ _ h₁ h₂
    let xs := @isSetAlgSimple_xSlice _ _ _ _ h₁ h₂ α₂
    have hα_mod : chargeIntegral α₁ (fun x ↦ α₂ (xSlice (Z₁ ∩ Z₂) x)) +
        chargeIntegral α₁ (fun x ↦ α₂ (xSlice (Z₁ ∪ Z₂) x)) = chargeIntegral α₁
        (fun x ↦ α₂ (xSlice Z₁ x)) + chargeIntegral α₁ (fun x ↦ α₂ (xSlice Z₂ x)) := by
      rw [← chargeIntegral_add_simple h₁ α₁ (fun x ↦ hα₂ (xm hZ_i x)) (fun x ↦ hα₂ (xm hZ_u x))
          (xs hZ_i) (xs hZ_u),
        ← chargeIntegral_add_simple h₁ α₁ (fun x ↦ hα₂ (xm hZ₁ x)) (fun x ↦ hα₂ (xm hZ₂ x))
          (xs hZ₁) (xs hZ₂)]
      congr 1; ext x; simp only [Pi.add_apply, xSlice_inter, xSlice_union]
      exact addContent_inter_add_union h₂ α₂ (xm hZ₁ x) (xm hZ₂ x)
    simp only [infSubmodCouplingB_def]; linarith
  · rw [infSubmodCouplingB_prod h₁ h₂ hφ₁0 hφ₂0 α₁ hα₂ hX₁ h₂.univ_mem
      (hφ₁_nn hX₁) (hφ₂_nn h₂.univ_mem), hα₂_univ]; ring
  · rw [infSubmodCouplingB_prod h₁ h₂ hφ₁0 hφ₂0 α₁ hα₂ h₁.univ_mem hX₂
      (hφ₁_nn h₁.univ_mem) (hφ₂_nn hX₂), hα₁_univ]; ring
end SubmodularCoupling
/-! ### 4. Basic Minorizing Charges and Polymatroid Couplings on Set Algebras -/
section PolymatroidCoupling
variable {J J₁ J₂ : Type*} {ℬ : Set (Set J)} {ℬ₁ : Set (Set J₁)} {ℬ₂ : Set (Set J₂)}
/-- Basic minorizing charges $\mathrm{bmm}(\varphi)$ of $\varphi$ on $(J, \mathcal{B})$. -/
def basicMinorizingCharges (ℬ : Set (Set J)) (φ : Set J → ℝ) : Set (AddContent ℝ ℬ) :=
  {α | IsNonnegCharge ℬ α ∧ α univ = φ univ ∧ ∀ ⦃A⦄, A ∈ ℬ → α A ≤ φ A}
lemma basicMinorizingCharges_def (ℬ : Set (Set J)) (φ : Set J → ℝ) : basicMinorizingCharges ℬ φ =
    {α | IsNonnegCharge ℬ α ∧ α univ = φ univ ∧ ∀ ⦃A⦄, A ∈ ℬ → α A ≤ φ A} := by rfl
@[simp, grind =] lemma mem_basicMinorizingCharges_iff {φ : Set J → ℝ} {α : AddContent ℝ ℬ} :
    α ∈ basicMinorizingCharges ℬ φ ↔
      IsNonnegCharge ℬ α ∧ α univ = φ univ ∧ ∀ ⦃A⦄, A ∈ ℬ → α A ≤ φ A := by rfl
private lemma exists_partition_respecting (hℬ : IsSetAlgebra ℬ) (S : Finset ↥ℬ) :
    ∃ (n : ℕ) (Q : MeasurablePartition ℬ n),
      ∀ A ∈ S, ∀ i : Fin n, Q.parts i ⊆ A.1 ∨ Disjoint (Q.parts i) A.1 := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨1, .univPart hℬ, by simp⟩
  | insert A S _ ih =>
    rcases ih with ⟨n, Q, hQ⟩; refine ⟨n * 2, Q.refine hℬ (.ofSet hℬ A.2), fun B hB k ↦ ?_⟩
    rcases Finset.mem_insert.mp hB with rfl | hBS
    · dsimp only [MeasurablePartition.refine, MeasurablePartition.ofSet]
      generalize (finProdFinEquiv.symm k).2 = j; fin_cases j <;> dsimp only
      exacts [Or.inl inter_subset_right,
        Or.inr (disjoint_of_subset_left inter_subset_right disjoint_compl_left)]
    · exact (hQ B hBS (finProdFinEquiv.symm k).1).imp (inter_subset_left.trans ·)
        (disjoint_of_subset_left inter_subset_left ·)
/-- Every polymatroid on a set algebra has nonempty `basicMinorizingCharges`. -/
theorem basicMinorizingCharges_nonempty (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ}
    (hφ : IsSetAlgPolymatroid ℬ φ) : (basicMinorizingCharges ℬ φ).Nonempty := by
  classical
  rcases isSetAlgPolymatroid_iff.mp hφ with ⟨hφ0, hφ_mono, hφ_sub⟩
  let K : Set (↥ℬ → ℝ) :=
    {f | ∀ A, f A ∈ Icc 0 (φ univ)} ∩ {f | f ⟨univ, hℬ.univ_mem⟩ = φ univ}
  have hK : IsCompact K := (isCompact_pi_infinite fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (continuous_apply _) continuous_const)
  let Cond := ↥ℬ ⊕ {ab : ↥ℬ × ↥ℬ // Disjoint ab.1.1 ab.2.1}
  let H : Cond → Set (↥ℬ → ℝ)
    | .inl A => {f | f A ≤ φ A.1}
    | .inr ab => {f | f ⟨ab.1.1.1 ∪ ab.1.2.1, hℬ.union_mem ab.1.1.2 ab.1.2.2⟩ =
        f ab.1.1 + f ab.1.2}
  have hH_cl : ∀ c, IsClosed (H c)
    | .inl _ => isClosed_le (continuous_apply _) continuous_const
    | .inr ab => isClosed_eq (continuous_apply _)
        (((continuous_apply ab.1.1).add (continuous_apply ab.1.2)).congr (Pi.add_apply _ _))
  have hfin_inter : ∀ u : Finset Cond, (K ∩ ⋂ c ∈ u, H c).Nonempty := fun u ↦ by
    let supp : Cond → Finset ↥ℬ | .inl A => {A} | .inr ab => {ab.1.1, ab.1.2}
    obtain ⟨n, Q, hQ⟩ := exists_partition_respecting hℬ (u.biUnion supp)
    let g (T : Finset (Fin n)) : ℝ := φ (⋃ i ∈ T, Q.parts i)
    have hgm (T : Finset (Fin n)) : (⋃ i ∈ T, Q.parts i) ∈ ℬ :=
      hℬ.biUnion_mem T fun i _ ↦ Q.parts_mem i
    have hg : IsPolymatroidFn g := ⟨by simp [g, hφ0], fun S T hST ↦ isSetAlgMonotone_iff.mp
      hφ_mono (hgm S) (hgm T) (biUnion_mono hST fun _ _ ↦ Subset.rfl),
      (TauCeti.isSubmodular_def g).mpr fun S T ↦ by
        have hs := isSetAlgSubmodular_iff.mp hφ_sub (hgm S) (hgm T); dsimp only [g]
        rw [show (⋃ i ∈ S ∪ T, Q.parts i) = (⋃ i ∈ S, Q.parts i) ∪ ⋃ i ∈ T, Q.parts i by
            ext z; simp [or_and_right, exists_or],
          show (⋃ i ∈ S ∩ T, Q.parts i) = (⋃ i ∈ S, Q.parts i) ∩ ⋃ i ∈ T, Q.parts i by
            ext z; simp only [mem_iUnion, mem_inter_iff, Finset.mem_inter]
            exact ⟨fun ⟨i, ⟨hS, hT⟩, hz⟩ ↦ ⟨⟨i, hS, hz⟩, ⟨i, hT, hz⟩⟩,
              fun ⟨⟨i, hS, hzi⟩, ⟨j, hT, hzj⟩⟩ ↦ ⟨i, ⟨hS, Q.part_eq hzi hzj ▸ hT⟩, hzi⟩⟩]
        linarith⟩
    let x := greedyVec g (.refl (Fin n))
    rcases hg.greedyVec_mem_polymatroid_and_basePolyhedron (.refl (Fin n)) with ⟨hxP, hxB⟩
    rcases mem_polymatroid_iff.mp hxP with ⟨hx_nn, hx_ep⟩
    have hx_u : ∑ i, x i = φ univ :=
      (mem_basePolyhedron_iff.mp hxB).2.trans (by simp [g, Q.iUnion_eq])
    have hx0 (i : Fin n) (hQi : Q.parts i = ∅) : x i = 0 := by
      dsimp only [x]; rw [show i = Equiv.refl (Fin n) i from rfl, greedyVec_sigma,
        chainPrefix_succ]; simp [g, hQi]
    let idx (X : Set J) := Finset.univ.filter fun i ↦ (Q.parts i).Nonempty ∧ Q.parts i ⊆ X
    refine ⟨fun X ↦ ∑ i ∈ idx X.1, x i, ⟨fun _ ↦ ⟨Finset.sum_nonneg fun i _ ↦ hx_nn i,
      (Finset.sum_le_univ_sum_of_nonneg hx_nn).trans_eq hx_u⟩,
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hx0 i (not_nonempty_iff_eq_empty.mp
        fun hne ↦ hi (Finset.mem_filter.mpr ⟨by simp, hne, subset_univ _⟩))).trans hx_u⟩,
      mem_iInter₂.mpr fun c hc ↦ ?_⟩
    cases c with
    | inl A =>
      have hresp := hQ A (Finset.mem_biUnion.mpr ⟨.inl A, hc, by simp [supp]⟩)
      exact (mem_extendedPolymatroid_iff.mp hx_ep (idx A.1)).trans_eq <| congrArg φ <|
        Subset.antisymm (iUnion₂_subset fun _ hi ↦ (Finset.mem_filter.mp hi).2.2) fun z hzA ↦
          let ⟨i, hzi⟩ := Q.exists_mem z
          (hresp i).elim (fun hs ↦
            mem_biUnion (Finset.mem_filter.mpr ⟨by simp, ⟨z, hzi⟩, hs⟩) hzi)
            fun hd ↦ (hd.le_bot ⟨hzi, hzA⟩).elim
    | inr ab =>
      have hresp := hQ ab.1.1 (Finset.mem_biUnion.mpr ⟨.inr ab, hc, by simp [supp]⟩)
      change ∑ i ∈ idx (ab.1.1.1 ∪ ab.1.2.1), x i =
        (∑ i ∈ idx ab.1.1.1, x i) + ∑ i ∈ idx ab.1.2.1, x i
      rw [show idx (ab.1.1.1 ∪ ab.1.2.1) = idx ab.1.1.1 ∪ idx ab.1.2.1 by
          ext i; simp only [idx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hne, hs⟩ ↦ (hresp i).elim (Or.inl ⟨hne, ·⟩) fun hd ↦ Or.inr ⟨hne, fun z hz ↦
              (hs hz).elim (fun hzA ↦ (hd.le_bot ⟨hz, hzA⟩).elim) id⟩,
            fun h ↦ h.elim (fun ⟨hne, hs⟩ ↦ ⟨hne, hs.trans subset_union_left⟩)
              fun ⟨hne, hs⟩ ↦ ⟨hne, hs.trans subset_union_right⟩⟩,
        Finset.sum_union (Finset.disjoint_left.mpr fun i hiA hiB ↦
          let ⟨⟨z, hzi⟩, hsA⟩ := (Finset.mem_filter.mp hiA).2
          ab.2.le_bot ⟨hsA hzi, (Finset.mem_filter.mp hiB).2.2 hzi⟩)]
  obtain ⟨f₀, ⟨hf₀_icc, hf₀_u⟩, hf₀H⟩ := hK.inter_iInter_nonempty H hH_cl hfin_inter
  have hH (c : Cond) : f₀ ∈ H c := mem_iInter.mp hf₀H c
  let m (A : Set J) : ℝ := if hA : A ∈ ℬ then f₀ ⟨A, hA⟩ else 0
  have hm {A : Set J} (hA : A ∈ ℬ) : m A = f₀ ⟨A, hA⟩ := by simp [m, hA]
  exact ⟨hℬ.isSetRing.addContent_of_union m
    ((hm hℬ.empty_mem).trans (le_antisymm ((hH (.inl ⟨∅, hℬ.empty_mem⟩)).trans_eq hφ0)
      (hf₀_icc ⟨∅, hℬ.empty_mem⟩).1))
    (fun {A B} hA hB hAB ↦ by
      rw [hm (hℬ.union_mem hA hB), hm hA, hm hB]; exact hH (.inr ⟨(⟨A, hA⟩, ⟨B, hB⟩), hAB⟩)),
    mem_basicMinorizingCharges_iff.mpr ⟨fun A hA ↦ (hm hA).symm ▸ (hf₀_icc ⟨A, hA⟩).1,
      (hm hℬ.univ_mem).trans hf₀_u, fun A hA ↦ (hm hA).trans_le (hH (.inl ⟨A, hA⟩))⟩⟩
/-- On rectangles, `infSubmodCouplingB` is minorized by $\varphi_1 \cdot \varphi_2$. -/
theorem infSubmodCouplingB_empty_and_prod_le (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    {φ₁ : Set J₁ → ℝ} {φ₂ : Set J₂ → ℝ} (hφ₁ : IsSetAlgPolymatroid ℬ₁ φ₁)
    (hφ₂ : IsSetAlgPolymatroid ℬ₂ φ₂) {α₁ : AddContent ℝ ℬ₁} {α₂ : AddContent ℝ ℬ₂}
    (hα₁ : α₁ ∈ basicMinorizingCharges ℬ₁ φ₁) (hα₂ : α₂ ∈ basicMinorizingCharges ℬ₂ φ₂) :
    infSubmodCouplingB φ₁ φ₂ α₁ α₂ ∅ = 0 ∧ ∀ ⦃Y₁⦄, Y₁ ∈ ℬ₁ → ∀ ⦃Y₂⦄, Y₂ ∈ ℬ₂ →
      infSubmodCouplingB φ₁ φ₂ α₁ α₂ (Y₁ ×ˢ Y₂) ≤ φ₁ Y₁ * φ₂ Y₂ ∧
        ((φ₁ Y₁ = α₁ Y₁ ∨ φ₂ Y₂ = α₂ Y₂) →
          infSubmodCouplingB φ₁ φ₂ α₁ α₂ (Y₁ ×ˢ Y₂) = φ₁ Y₁ * φ₂ Y₂) := by
  rcases isSetAlgPolymatroid_iff.mp hφ₁, isSetAlgPolymatroid_iff.mp hφ₂ with
    ⟨⟨hφ₁0, _, _⟩, ⟨hφ₂0, _, _⟩⟩
  rcases mem_basicMinorizingCharges_iff.mp hα₁, mem_basicMinorizingCharges_iff.mp hα₂ with
    ⟨⟨_, _, hα₁_le⟩, ⟨hα₂_nn, _, hα₂_le⟩⟩
  refine ⟨?_, fun Y₁ hY₁ Y₂ hY₂ ↦ ?_⟩
  · rw [show (∅ : Set (J₁ × J₂)) = (∅ : Set J₁) ×ˢ (∅ : Set J₂) by simp,
      infSubmodCouplingB_prod h₁ h₂ hφ₁0 hφ₂0 α₁ hα₂_nn h₁.empty_mem h₂.empty_mem
        (hφ₁.nonneg h₁ h₁.empty_mem) (hφ₂.nonneg h₂ h₂.empty_mem),
      hφ₁0, hφ₂0, addContent_empty, addContent_empty]; ring
  · have hprod := infSubmodCouplingB_prod h₁ h₂ hφ₁0 hφ₂0 α₁ hα₂_nn hY₁ hY₂
      (hφ₁.nonneg h₁ hY₁) (hφ₂.nonneg h₂ hY₂)
    exact ⟨hprod ▸ by nlinarith [hα₁_le hY₁, hα₂_le hY₂], fun heq ↦ by
      rw [hprod]; rcases heq with h | h <;> [rw [h]; rw [h]] <;> ring⟩
/-- Monotone hull of `infSubmodCouplingB` over supersets in the product set algebra. -/
noncomputable def infPolymatroidCoupling (ℬ₁ : Set (Set J₁)) (ℬ₂ : Set (Set J₂))
    (φ₁ : Set J₁ → ℝ) (φ₂ : Set J₂ → ℝ) (α₁ : AddContent ℝ ℬ₁) (α₂ : AddContent ℝ ℬ₂)
    (Z : Set (J₁ × J₂)) : ℝ :=
  sInf (infSubmodCouplingB φ₁ φ₂ α₁ α₂ '' {Z' | Z' ∈ prodSetAlgebra ℬ₁ ℬ₂ ∧ Z ⊆ Z'})
lemma infPolymatroidCoupling_def (ℬ₁ : Set (Set J₁)) (ℬ₂ : Set (Set J₂))
    (φ₁ : Set J₁ → ℝ) (φ₂ : Set J₂ → ℝ) (α₁ : AddContent ℝ ℬ₁) (α₂ : AddContent ℝ ℬ₂)
    (Z : Set (J₁ × J₂)) : infPolymatroidCoupling ℬ₁ ℬ₂ φ₁ φ₂ α₁ α₂ Z =
      sInf (infSubmodCouplingB φ₁ φ₂ α₁ α₂ '' {Z' | Z' ∈ prodSetAlgebra ℬ₁ ℬ₂ ∧ Z ⊆ Z'}) := by rfl
private lemma bddBelow_infSubmodCouplingB (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    {φ₁ : Set J₁ → ℝ} {φ₂ : Set J₂ → ℝ} {α₁ : AddContent ℝ ℬ₁} {α₂ : AddContent ℝ ℬ₂}
    (hα₁ : α₁ ∈ basicMinorizingCharges ℬ₁ φ₁) (hα₂ : α₂ ∈ basicMinorizingCharges ℬ₂ φ₂)
    (Z : Set (J₁ × J₂)) : BddBelow
      (infSubmodCouplingB φ₁ φ₂ α₁ α₂ '' {Z' | Z' ∈ prodSetAlgebra ℬ₁ ℬ₂ ∧ Z ⊆ Z'}) := by
  rcases mem_basicMinorizingCharges_iff.mp hα₁, mem_basicMinorizingCharges_iff.mp hα₂ with
    ⟨⟨hα₁_nn, _, _⟩, ⟨hα₂_nn, _, hα₂_le⟩⟩
  refine ⟨0, fun _ ⟨Z', ⟨hZ', _⟩, h⟩ ↦ h ▸ ?_⟩; rw [infSubmodCouplingB_def]
  linarith [chargeIntegral_simple_le h₁ hα₁_nn (isSetAlgSimple_xSlice h₁ h₂ α₂ hZ')
    (isSetAlgSimple_xSlice h₁ h₂ φ₂ hZ')
    (fun x ↦ hα₂_le (xSlice_mem_of_mem_prodSetAlgebra h₁ h₂ hZ' x)),
    chargeIntegral_nonneg hα₂_nn ((isSetAlgSimple_ySlice h₁ h₂ φ₁ hZ').isSetAlgMeasurable h₂)]
/-- `infPolymatroidCoupling` is monotone and submodular on the product set algebra. -/
theorem infPolymatroidCoupling_monotone_and_submodular (h₁ : IsSetAlgebra ℬ₁)
    (h₂ : IsSetAlgebra ℬ₂) {φ₁ : Set J₁ → ℝ} {φ₂ : Set J₂ → ℝ}
    (hφ₁ : IsSetAlgPolymatroid ℬ₁ φ₁) (hφ₂ : IsSetAlgPolymatroid ℬ₂ φ₂)
    {α₁ : AddContent ℝ ℬ₁} {α₂ : AddContent ℝ ℬ₂}
    (hα₁ : α₁ ∈ basicMinorizingCharges ℬ₁ φ₁) (hα₂ : α₂ ∈ basicMinorizingCharges ℬ₂ φ₂) :
    IsSetAlgMonotone (prodSetAlgebra ℬ₁ ℬ₂) (infPolymatroidCoupling ℬ₁ ℬ₂ φ₁ φ₂ α₁ α₂) ∧
      IsSetAlgSubmodular (prodSetAlgebra ℬ₁ ℬ₂) (infPolymatroidCoupling ℬ₁ ℬ₂ φ₁ φ₂ α₁ α₂) := by
  let ℬ := prodSetAlgebra ℬ₁ ℬ₂; have hℬ := isSetAlgebra_prodSetAlgebra ℬ₁ ℬ₂
  let b := infSubmodCouplingB φ₁ φ₂ α₁ α₂
  rcases isSetAlgPolymatroid_iff.mp hφ₁, isSetAlgPolymatroid_iff.mp hφ₂ with
    ⟨⟨hφ₁0, _, hφ₁_sub⟩, ⟨hφ₂0, _, hφ₂_sub⟩⟩
  rcases mem_basicMinorizingCharges_iff.mp hα₁, mem_basicMinorizingCharges_iff.mp hα₂ with
    ⟨⟨hα₁_nn, hα₁_u, _⟩, ⟨hα₂_nn, hα₂_u, _⟩⟩
  have hb_sub := (infSubmodCouplingB_isSubmodular_and_coupling h₁ h₂ (fun _ ↦ hφ₁.nonneg h₁)
    (fun _ ↦ hφ₂.nonneg h₂) hφ₁0 hφ₂0 hφ₁_sub hφ₂_sub hα₁_nn hα₂_nn hα₁_u hα₂_u).1
  refine ⟨isSetAlgMonotone_iff.mpr fun Z₁ Z₂ _ hZ₂ hsub ↦ ?_,
    isSetAlgSubmodular_iff.mpr fun Z₁ Z₂ hZ₁ hZ₂ ↦ le_of_forall_pos_lt_add fun δ hδ ↦ ?_⟩
  · exact csInf_le_csInf (bddBelow_infSubmodCouplingB h₁ h₂ hα₁ hα₂ Z₁)
      ⟨b Z₂, Z₂, ⟨hZ₂, Subset.rfl⟩, rfl⟩ (image_mono fun _ ⟨hZ', hZ₂'⟩ ↦ ⟨hZ', hsub.trans hZ₂'⟩)
  · have hex {Z : Set (J₁ × J₂)} (hZ : Z ∈ ℬ) : ∃ Z' ∈ ℬ, Z ⊆ Z' ∧
        b Z' < infPolymatroidCoupling ℬ₁ ℬ₂ φ₁ φ₂ α₁ α₂ Z + δ / 2 := by
      obtain ⟨_, ⟨Z', ⟨hZ', hs⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
        (⟨b Z, Z, ⟨hZ, Subset.rfl⟩, rfl⟩ : (b '' {Z' | Z' ∈ ℬ ∧ Z ⊆ Z'}).Nonempty)
        (lt_add_of_pos_right (infPolymatroidCoupling ℬ₁ ℬ₂ φ₁ φ₂ α₁ α₂ Z) (half_pos hδ))
      exact ⟨Z', hZ', hs, hlt⟩
    obtain ⟨Z'₁, hZ'₁, hs₁, hlt₁⟩ := hex hZ₁; obtain ⟨Z'₂, hZ'₂, hs₂, hlt₂⟩ := hex hZ₂
    simp only [infPolymatroidCoupling_def, b] at hlt₁ hlt₂ ⊢
    linarith [isSetAlgSubmodular_iff.mp hb_sub hZ'₁ hZ'₂,
      csInf_le (bddBelow_infSubmodCouplingB h₁ h₂ hα₁ hα₂ (Z₁ ∩ Z₂))
        ⟨Z'₁ ∩ Z'₂, ⟨hℬ.inter_mem hZ'₁ hZ'₂, inter_subset_inter hs₁ hs₂⟩, rfl⟩,
      csInf_le (bddBelow_infSubmodCouplingB h₁ h₂ hα₁ hα₂ (Z₁ ∪ Z₂))
        ⟨Z'₁ ∪ Z'₂, ⟨hℬ.union_mem hZ'₁ hZ'₂, union_subset_union hs₁ hs₂⟩, rfl⟩]
private lemma chargeIntegral_xSlice_lower (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    {φ₂ : Set J₂ → ℝ} (hφ₂ : IsSetAlgPolymatroid ℬ₂ φ₂) {α₁ : AddContent ℝ ℬ₁}
    (hα₁ : IsNonnegCharge ℬ₁ α₁) {α₂ : AddContent ℝ ℬ₂} (hα₂ : α₂ ∈ basicMinorizingCharges ℬ₂ φ₂)
    {Y₁ : Set J₁} {Y₂ : Set J₂} (hY₁ : Y₁ ∈ ℬ₁) (hY₂ : Y₂ ∈ ℬ₂)
    {Z : Set (J₁ × J₂)} (hZ : Z ∈ prodSetAlgebra ℬ₁ ℬ₂) (hsub : Y₁ ×ˢ Y₂ ⊆ Z) :
    α₁ Y₁ * φ₂ Y₂ + chargeIntegral α₁ (fun x ↦ α₂ (xSlice (Z \ (Y₁ ×ˢ univ)) x)) ≤
      chargeIntegral α₁ (fun x ↦ φ₂ (xSlice Z x)) := by
  rcases isSetAlgPolymatroid_iff.mp hφ₂, mem_basicMinorizingCharges_iff.mp hα₂ with
    ⟨⟨hφ₂0, hφ₂_mono, _⟩, ⟨hα₂_nn, _, hα₂_le⟩⟩
  have hrect := prod_mem_prodSetAlgebra hY₁ hY₂
  have hD₁ := (isSetAlgebra_prodSetAlgebra ℬ₁ ℬ₂).sdiff_mem hZ
    (prod_mem_prodSetAlgebra hY₁ h₂.univ_mem)
  let xm := @xSlice_mem_of_mem_prodSetAlgebra _ _ _ _ h₁ h₂
  let xs := @isSetAlgSimple_xSlice _ _ _ _ h₁ h₂
  rw [← chargeIntegral_xSlice_prod h₁ α₁ hφ₂0 hY₁ (hφ₂.nonneg h₂ hY₂),
    ← chargeIntegral_add_simple h₁ α₁ (fun x ↦ hφ₂.nonneg h₂ (xm hrect x))
      (fun x ↦ hα₂_nn (xm hD₁ x)) (xs φ₂ hrect) (xs α₂ hD₁)]
  refine chargeIntegral_simple_le h₁ hα₁ ((xs φ₂ hrect).add h₁ (xs α₂ hD₁)) (xs φ₂ hZ) fun x ↦ ?_
  simp only [Pi.add_apply]; by_cases hx : x ∈ Y₁
  · rw [xSlice_prod_of_mem hx, show xSlice (Z \ (Y₁ ×ˢ univ)) x = ∅ by ext y; simp [hx],
      addContent_empty, add_zero]
    exact isSetAlgMonotone_iff.mp hφ₂_mono hY₂ (xm hZ x) fun _ hy ↦
      mem_xSlice_iff.mpr (hsub ⟨hx, hy⟩)
  · rw [xSlice_prod_of_notMem hx, hφ₂0, zero_add,
      show xSlice (Z \ (Y₁ ×ˢ univ)) x = xSlice Z x by ext y; simp [hx]]; exact hα₂_le (xm hZ x)
/-- On rectangles $Y_1 \times Y_2$, `infPolymatroidCoupling` equals `infSubmodCouplingB`. -/
theorem infPolymatroidCoupling_prod_eq (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    {φ₁ : Set J₁ → ℝ} {φ₂ : Set J₂ → ℝ} (hφ₁ : IsSetAlgPolymatroid ℬ₁ φ₁)
    (hφ₂ : IsSetAlgPolymatroid ℬ₂ φ₂) {α₁ : AddContent ℝ ℬ₁} {α₂ : AddContent ℝ ℬ₂}
    (hα₁ : α₁ ∈ basicMinorizingCharges ℬ₁ φ₁) (hα₂ : α₂ ∈ basicMinorizingCharges ℬ₂ φ₂)
    {Y₁ : Set J₁} {Y₂ : Set J₂} (hY₁ : Y₁ ∈ ℬ₁) (hY₂ : Y₂ ∈ ℬ₂) :
    infPolymatroidCoupling ℬ₁ ℬ₂ φ₁ φ₂ α₁ α₂ (Y₁ ×ˢ Y₂) =
      infSubmodCouplingB φ₁ φ₂ α₁ α₂ (Y₁ ×ˢ Y₂) := by
  have hℬ := isSetAlgebra_prodSetAlgebra ℬ₁ ℬ₂; have hrect := prod_mem_prodSetAlgebra hY₁ hY₂
  rcases isSetAlgPolymatroid_iff.mp hφ₁, isSetAlgPolymatroid_iff.mp hφ₂ with
    ⟨⟨hφ₁0, _, _⟩, ⟨hφ₂0, _, _⟩⟩
  rcases mem_basicMinorizingCharges_iff.mp hα₁, mem_basicMinorizingCharges_iff.mp hα₂ with
    ⟨⟨hα₁_nn, _, _⟩, ⟨hα₂_nn, _, _⟩⟩
  refine le_antisymm
    (csInf_le (bddBelow_infSubmodCouplingB h₁ h₂ hα₁ hα₂ _) ⟨Y₁ ×ˢ Y₂, ⟨hrect, Subset.rfl⟩, rfl⟩)
    (le_csInf ⟨_, Y₁ ×ˢ Y₂, ⟨hrect, Subset.rfl⟩, rfl⟩ fun _ ⟨Z, ⟨hZ, hsub⟩, h⟩ ↦ h ▸ ?_)
  let D₁ := Z \ (Y₁ ×ˢ univ); let D₂ := Z \ (univ ×ˢ Y₂)
  have hD₁ := hℬ.sdiff_mem hZ (prod_mem_prodSetAlgebra hY₁ h₂.univ_mem)
  have hD₂ := hℬ.sdiff_mem hZ (prod_mem_prodSetAlgebra h₁.univ_mem hY₂)
  have hineq₁ := chargeIntegral_xSlice_lower h₁ h₂ hφ₂ hα₁_nn hα₂ hY₁ hY₂ hZ hsub
  have hineq₂ := chargeIntegral_xSlice_lower h₂ h₁ hφ₁ hα₂_nn hα₁ hY₂ hY₁
    (swap_preimage_mem_prodSetAlgebra hZ) fun p hp ↦ hsub ⟨hp.2, hp.1⟩
  rw [show (Prod.swap ⁻¹' Z) \ (Y₂ ×ˢ univ) = Prod.swap ⁻¹' D₂ by ext ⟨y, x⟩; simp [D₂]] at hineq₂
  simp_rw [← ySlice_eq_xSlice_swap D₂, ← ySlice_eq_xSlice_swap Z] at hineq₂
  rw [← chargeIntegral_slice_comm h₁ h₂ hα₁_nn hα₂_nn hD₂, mul_comm (α₂ Y₂) (φ₁ Y₁)] at hineq₂
  let xm := @xSlice_mem_of_mem_prodSetAlgebra _ _ _ _ h₁ h₂
  let xs := @isSetAlgSimple_xSlice _ _ _ _ h₁ h₂ α₂
  have hineq₃ : chargeIntegral α₁ (fun x ↦ α₂ (xSlice Z x)) ≤
      α₁ Y₁ * α₂ Y₂ + chargeIntegral α₁ (fun x ↦ α₂ (xSlice D₁ x)) +
        chargeIntegral α₁ (fun x ↦ α₂ (xSlice D₂ x)) := by
    rw [← chargeIntegral_xSlice_prod h₁ α₁ addContent_empty hY₁ (hα₂_nn hY₂),
      ← chargeIntegral_add_simple h₁ α₁ (fun x ↦ hα₂_nn (xm hrect x))
        (fun x ↦ hα₂_nn (xm hD₁ x)) (xs hrect) (xs hD₁),
      ← chargeIntegral_add_simple h₁ α₁
        (f₁ := (fun x ↦ α₂ (xSlice (Y₁ ×ˢ Y₂) x)) + fun x ↦ α₂ (xSlice D₁ x))
        (fun x ↦ add_nonneg (hα₂_nn (xm hrect x)) (hα₂_nn (xm hD₁ x)))
        (fun x ↦ hα₂_nn (xm hD₂ x)) ((xs hrect).add h₁ (xs hD₁)) (xs hD₂)]
    refine chargeIntegral_simple_le h₁ hα₁_nn (xs hZ)
      (((xs hrect).add h₁ (xs hD₁)).add h₁ (xs hD₂)) fun x ↦ ?_
    simp only [Pi.add_apply]
    have hcov : xSlice Z x ⊆ (xSlice (Y₁ ×ˢ Y₂) x ∪ xSlice D₁ x) ∪ xSlice D₂ x := fun y hy ↦ by
      rw [mem_xSlice_iff] at hy; by_cases hxY : x ∈ Y₁
      · exact (Classical.em (y ∈ Y₂)).elim
          (fun hyY ↦ Or.inl (Or.inl (mem_xSlice_iff.mpr ⟨hxY, hyY⟩)))
          fun hyY ↦ Or.inr (mem_xSlice_iff.mpr ⟨hy, fun h ↦ hyY h.2⟩)
      · exact Or.inl (Or.inr (mem_xSlice_iff.mpr ⟨hy, fun h ↦ hxY h.1⟩))
    exact (hα₂_nn.mono h₂ (xm hZ x)
      (h₂.union_mem (h₂.union_mem (xm hrect x) (xm hD₁ x)) (xm hD₂ x)) hcov).trans
      ((hα₂_nn.union_le h₂ (h₂.union_mem (xm hrect x) (xm hD₁ x)) (xm hD₂ x)).trans
        (add_le_add_left (hα₂_nn.union_le h₂ (xm hrect x) (xm hD₁ x)) _))
  rw [infSubmodCouplingB_prod h₁ h₂ hφ₁0 hφ₂0 α₁ hα₂_nn hY₁ hY₂
    (hφ₁.nonneg h₁ hY₁) (hφ₂.nonneg h₂ hY₂), infSubmodCouplingB_def]; linarith
/-- Any two polymatroid functions over set algebras admit a polymatroid coupling. -/
theorem exists_setAlg_polymatroid_coupling (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂)
    {φ₁ : Set J₁ → ℝ} {φ₂ : Set J₂ → ℝ} (hφ₁ : IsSetAlgPolymatroid ℬ₁ φ₁)
    (hφ₂ : IsSetAlgPolymatroid ℬ₂ φ₂) : ∃ φ : Set (J₁ × J₂) → ℝ,
      IsSetAlgPolymatroid (prodSetAlgebra ℬ₁ ℬ₂) φ ∧ IsSetAlgCoupling ℬ₁ ℬ₂ φ φ₁ φ₂ := by
  obtain ⟨α₁, hα₁⟩ := basicMinorizingCharges_nonempty h₁ hφ₁
  obtain ⟨α₂, hα₂⟩ := basicMinorizingCharges_nonempty h₂ hφ₂
  rcases infPolymatroidCoupling_monotone_and_submodular h₁ h₂ hφ₁ hφ₂ hα₁ hα₂,
    infSubmodCouplingB_empty_and_prod_le h₁ h₂ hφ₁ hφ₂ hα₁ hα₂ with
    ⟨⟨hmono, hsub⟩, ⟨hb0, hb_prod⟩⟩
  rcases mem_basicMinorizingCharges_iff.mp hα₁, mem_basicMinorizingCharges_iff.mp hα₂ with
    ⟨⟨_, hα₁_u, _⟩, ⟨_, hα₂_u, _⟩⟩
  refine ⟨infPolymatroidCoupling ℬ₁ ℬ₂ φ₁ φ₂ α₁ α₂, isSetAlgPolymatroid_iff.mpr ⟨?_, hmono, hsub⟩,
    isSetAlgCoupling_iff.mpr ⟨fun X₁ hX₁ ↦ ?_, fun X₂ hX₂ ↦ ?_⟩⟩
  · have hemp : (∅ : Set (J₁ × J₂)) = (∅ : Set J₁) ×ˢ (∅ : Set J₂) := by simp
    rw [hemp, infPolymatroidCoupling_prod_eq h₁ h₂ hφ₁ hφ₂ hα₁ hα₂ h₁.empty_mem h₂.empty_mem,
      ← hemp, hb0]
  · exact (infPolymatroidCoupling_prod_eq h₁ h₂ hφ₁ hφ₂ hα₁ hα₂ hX₁ h₂.univ_mem).trans
      ((hb_prod hX₁ h₂.univ_mem).2 (Or.inr hα₂_u.symm))
  · exact (infPolymatroidCoupling_prod_eq h₁ h₂ hφ₁ hφ₂ hα₁ hα₂ h₁.univ_mem hX₂).trans
      ((hb_prod h₁.univ_mem hX₂).2 (Or.inl hα₁_u.symm))
end PolymatroidCoupling
end Papers.arxiv_2411_02197
