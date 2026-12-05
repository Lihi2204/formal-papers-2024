module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Generalized percolation games on the $2$-dimensional square lattice, and
   ergodicity of associated probabilistic cellular automata", arXiv:2405.12199,
   https://arxiv.org/abs/2405.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12199.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Cylinder Probability Calculus, Percolation-Game PCAs, and Parameter Reductions

Translation/reflection invariance on $\mathcal{A}^{\mathbb{Z}}$, consecutive cylinder-set
probabilities $\mu(w)$, pushforward expansion formulas for 1D `{0, 1}` PCAs (Lemmas 8.1 and 8.2),
the concrete percolation-game PCAs $G_{p,q,r}$, $\widehat{G}_{p,q,r}$, $E_{r',s'}$, and
$\widehat{E}_{r',s'}$, the four-parameter-to-three-parameter and bond-to-generalized reductions
(Sections 1.2 and 3.3), and Dobrushin regime comparisons (Section 3.4).

## Main declarations

- `Papers.«arxiv-2405.12199».shift1D`, `Papers.«arxiv-2405.12199».reflect1D`,
  `Papers.«arxiv-2405.12199».IsTransInvariant`, `Papers.«arxiv-2405.12199».IsReflInvariant`,
  `Papers.«arxiv-2405.12199».IsTransReflInvariant`: spatial symmetries and invariant measures.
- `Papers.«arxiv-2405.12199».wordCyl`, `Papers.«arxiv-2405.12199».cylProb`,
  `Papers.«arxiv-2405.12199».cylProb_eq_sum_cons`,
  `Papers.«arxiv-2405.12199».cylProb_eq_sum_append`,
  `Papers.«arxiv-2405.12199».cylProb_step_ofFn`: consecutive cylinder probabilities, marginalization
  (Lemma 8.1), and pushforward expansion under one PCA step (Lemma 8.2).
- `Papers.«arxiv-2405.12199».genEnvPCA`, `Papers.«arxiv-2405.12199».genBasePCA`,
  `Papers.«arxiv-2405.12199».bondEnvPCA`, `Papers.«arxiv-2405.12199».bondBasePCA`: concrete 1D PCAs
  associated with generalized and bond percolation games.
- `Papers.«arxiv-2405.12199».bondEnvPCA_eq_genEnvPCA`,
  `Papers.«arxiv-2405.12199».bondBasePCA_eq_genBasePCA`,
  `Papers.«arxiv-2405.12199».fourParamEnvTrans_eq_genEnvTrans`: algebraic reductions between
  percolation-game families.
- `Papers.«arxiv-2405.12199».InDobrushinRegimeA`, `Papers.«arxiv-2405.12199».InDobrushinRegimeB`:
  classical symmetric elementary PCA ergodicity regimes and threshold comparisons.

## Source correspondence

- `Revised_version_25th_August_2025.tex`:
  `\label{subsec:three_parameter_suffices}`, `\label{subsubsec:specific_PCAs}`,
  `\label{subsubsec:bond_to_generalized}`, `\label{subsubsec:contribution_PCA}`,
  `\label{lem:pushforward_1}`, `\label{lem:pushforward_2}`.
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace Papers.arxiv_2405_12199

/-! ### 1. Translation & Reflection Invariance and Cylinder Probability Calculus -/

section ShiftReflectAndCylinders
variable {A : Type*}

/-- Spatial translation $\mathfrak{T}^y : \mathcal{A}^{\mathbb{Z}} \to \mathcal{A}^{\mathbb{Z}}$
mapping $\eta$ to $x \mapsto \eta(x + y)$. -/
def shift1D (y : ℤ) (η : ℤ → A) : ℤ → A := fun x ↦ η (x + y)

@[simp, grind =] lemma shift1D_apply (y : ℤ) (η : ℤ → A) (x : ℤ) : shift1D y η x = η (x + y) := rfl
@[simp, grind =] lemma shift1D_zero (η : ℤ → A) : shift1D 0 η = η := by ext x; simp [shift1D]
lemma shift1D_add (y₁ y₂ : ℤ) (η : ℤ → A) :
    shift1D y₁ (shift1D y₂ η) = shift1D (y₁ + y₂) η := by ext x; simp [shift1D, add_assoc]

/-- Spatial reflection $\mathfrak{R} : \mathcal{A}^{\mathbb{Z}} \to \mathcal{A}^{\mathbb{Z}}$
mapping $\eta$ to $x \mapsto \eta(-x)$. -/
def reflect1D (η : ℤ → A) : ℤ → A := fun x ↦ η (-x)

@[simp, grind =] lemma reflect1D_apply (η : ℤ → A) (x : ℤ) : reflect1D η x = η (-x) := rfl
@[simp, grind =] lemma reflect1D_reflect1D (η : ℤ → A) : reflect1D (reflect1D η) = η := by
  ext x; simp [reflect1D]

lemma continuous_shift1D [TopologicalSpace A] (y : ℤ) :
    Continuous (shift1D y : (ℤ → A) → (ℤ → A)) :=
  continuous_pi (fun x ↦ continuous_apply (x + y))

lemma measurable_shift1D [MeasurableSpace A] (y : ℤ) :
    Measurable (shift1D y : (ℤ → A) → (ℤ → A)) :=
  Measurable.of_eval (fun x ↦ measurable_pi_apply (x + y))

lemma continuous_reflect1D [TopologicalSpace A] : Continuous (reflect1D : (ℤ → A) → (ℤ → A)) :=
  continuous_pi (fun x ↦ continuous_apply (-x))

lemma measurable_reflect1D [MeasurableSpace A] : Measurable (reflect1D : (ℤ → A) → (ℤ → A)) :=
  Measurable.of_eval (fun x ↦ measurable_pi_apply (-x))

section Invariance
variable [MeasurableSpace A]

/-- Translation invariance of a probability measure $\mu$ on $\mathcal{A}^{\mathbb{Z}}$. -/
def IsTransInvariant (μ : ProbabilityMeasure (ℤ → A)) : Prop := ∀ y : ℤ, μ.map (shift1D y) = μ

@[simp, grind =] lemma isTransInvariant_iff (μ : ProbabilityMeasure (ℤ → A)) :
    IsTransInvariant μ ↔ ∀ y : ℤ, μ.map (shift1D y) = μ := Iff.rfl

/-- Reflection invariance of a probability measure $\mu$ on $\mathcal{A}^{\mathbb{Z}}$. -/
def IsReflInvariant (μ : ProbabilityMeasure (ℤ → A)) : Prop := μ.map reflect1D = μ

@[simp, grind =] lemma isReflInvariant_iff (μ : ProbabilityMeasure (ℤ → A)) :
    IsReflInvariant μ ↔ μ.map reflect1D = μ := Iff.rfl

/-- Combined translation and reflection invariance on $\mathcal{A}^{\mathbb{Z}}$. -/
def IsTransReflInvariant (μ : ProbabilityMeasure (ℤ → A)) : Prop :=
  IsTransInvariant μ ∧ IsReflInvariant μ

@[simp, grind =] lemma isTransReflInvariant_iff (μ : ProbabilityMeasure (ℤ → A)) :
    IsTransReflInvariant μ ↔ IsTransInvariant μ ∧ IsReflInvariant μ := Iff.rfl

lemma IsTransInvariant.measure_preimage_shift1D {μ : ProbabilityMeasure (ℤ → A)}
    (hT : IsTransInvariant μ) (y : ℤ) {s : Set (ℤ → A)} (hs : MeasurableSet s) :
    (μ : Measure (ℤ → A)) (shift1D y ⁻¹' s) = (μ : Measure (ℤ → A)) s := by
  have hmap := congrArg ProbabilityMeasure.toMeasure (hT y)
  rw [ProbabilityMeasure.toMeasure_map] at hmap
  rw [← Measure.map_apply (measurable_shift1D y) hs, hmap]

lemma IsReflInvariant.measure_preimage_reflect1D {μ : ProbabilityMeasure (ℤ → A)}
    (hR : IsReflInvariant μ) {s : Set (ℤ → A)} (hs : MeasurableSet s) :
    (μ : Measure (ℤ → A)) (reflect1D ⁻¹' s) = (μ : Measure (ℤ → A)) s := by
  have hmap := congrArg ProbabilityMeasure.toMeasure hR
  rw [ProbabilityMeasure.toMeasure_map] at hmap
  rw [← Measure.map_apply measurable_reflect1D hs, hmap]

end Invariance

/-- Consecutive word cylinder $(w_0, \ldots, w_{\ell-1})_{x_0, \ldots, x_0 + \ell - 1}$ in
$\mathcal{A}^{\mathbb{Z}}$. -/
def wordCyl (x₀ : ℤ) (w : List A) : Set (ℤ → A) :=
  {η | ∀ i : Fin w.length, η (x₀ + (i : ℤ)) = w[i]}

@[simp, grind =] lemma mem_wordCyl_iff {x₀ : ℤ} {w : List A} {η : ℤ → A} :
    η ∈ wordCyl x₀ w ↔ ∀ i : Fin w.length, η (x₀ + (i : ℤ)) = w[i] := Iff.rfl

@[simp] lemma wordCyl_nil (x₀ : ℤ) : wordCyl x₀ ([] : List A) = Set.univ := by
  ext η; simp [wordCyl]

lemma wordCyl_singleton (x₀ : ℤ) (a : A) : wordCyl x₀ [a] = {η | η x₀ = a} := by
  ext η; simp [wordCyl]

lemma wordCyl_cons (x₀ : ℤ) (a : A) (w : List A) :
    wordCyl x₀ (a :: w) = {η | η x₀ = a} ∩ wordCyl (x₀ + 1) w := by
  ext η
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_wordCyl_iff, List.length_cons]
  refine ⟨fun h ↦ ⟨by simpa using h ⟨0, Nat.zero_lt_succ _⟩, fun i ↦ ?_⟩,
    fun ⟨h0, hw⟩ i ↦ Fin.cases (by simpa using h0) (fun j ↦ ?_) i⟩
  · simpa [add_assoc, add_comm (1 : ℤ)] using h i.succ
  · simpa [add_assoc, add_comm (1 : ℤ)] using hw j

lemma wordCyl_append_singleton (x₀ : ℤ) (w : List A) (a : A) :
    wordCyl x₀ (w ++ [a]) = wordCyl x₀ w ∩ {η | η (x₀ + (w.length : ℤ)) = a} := by
  ext η
  simp only [Set.mem_inter_iff, mem_wordCyl_iff, Set.mem_ofPred_eq]
  have hlen : (w ++ [a]).length = w.length + 1 := by simp
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · simpa [List.getElem_append_left i.2] using h ⟨i.1, by omega⟩
    · simpa using h ⟨w.length, by omega⟩
  · rintro ⟨hw, hlast⟩ ⟨i, hi⟩
    by_cases hlt : i < w.length
    · simpa [List.getElem_append_left hlt] using hw ⟨i, hlt⟩
    · obtain rfl : i = w.length := by omega
      simpa using hlast

lemma isClopen_wordCyl [TopologicalSpace A] [DiscreteTopology A] (x₀ : ℤ) (w : List A) :
    IsClopen (wordCyl x₀ w) := by
  rw [show wordCyl x₀ w = ⋂ i : Fin w.length, (fun η : ℤ → A ↦ η (x₀ + (i : ℤ))) ⁻¹' {w[i]} by
    ext η; simp [wordCyl]]
  exact isClopen_iInter_of_finite (fun _ ↦
    IsClopen.preimage ⟨isClosed_discrete _, isOpen_discrete _⟩ (continuous_apply _))

lemma measurableSet_wordCyl [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (x₀ : ℤ) (w : List A) : MeasurableSet (wordCyl x₀ w) := by
  rw [show wordCyl x₀ w = ⋂ i : Fin w.length, (fun η : ℤ → A ↦ η (x₀ + (i : ℤ))) ⁻¹' {w[i]} by
    ext η; simp [wordCyl]]
  exact MeasurableSet.iInter (fun _ ↦ measurable_pi_apply _ MeasurableSet.of_discrete)

lemma preimage_shift1D_wordCyl (y x₀ : ℤ) (w : List A) :
    shift1D y ⁻¹' wordCyl x₀ w = wordCyl (x₀ + y) w := by
  ext η; simp only [Set.mem_preimage, mem_wordCyl_iff, shift1D_apply]
  exact forall_congr' fun _ ↦ by ring_nf

lemma preimage_reflect1D_wordCyl (w : List A) :
    reflect1D ⁻¹' wordCyl 0 w = wordCyl (-((w.length : ℤ) - 1)) w.reverse := by
  ext η
  simp only [Set.mem_preimage, mem_wordCyl_iff, reflect1D_apply]
  have hlen : w.reverse.length = w.length := List.length_reverse
  constructor <;> intro h ⟨i, hi⟩
  · have hrev : w.length - 1 - i < w.length := by omega
    have hval := h ⟨w.length - 1 - i, hrev⟩
    have hget : w.reverse[i] = w[w.length - 1 - i] := List.getElem_reverse hi
    have hidx : -((w.length : ℤ) - 1) + (i : ℤ) = -(((w.length - 1 - i : ℕ) : ℤ)) := by omega
    change η (-((w.length : ℤ) - 1) + (i : ℤ)) = w.reverse[i]
    rw [hidx, hget]; simpa using hval
  · have hrev : w.length - 1 - i < w.reverse.length := by omega
    have hval : η (-((w.length : ℤ) - 1) + ((w.length - 1 - i : ℕ) : ℤ)) =
        w.reverse[w.length - 1 - i] := h ⟨w.length - 1 - i, hrev⟩
    have hget : w.reverse[w.length - 1 - i] = w[i] := by
      rw [List.getElem_reverse hrev]; congr 1; omega
    have hidx : -((w.length : ℤ) - 1) + ((w.length - 1 - i : ℕ) : ℤ) = -(0 + (i : ℤ)) := by omega
    rwa [hidx, hget] at hval

section CylProbBasic
variable [MeasurableSpace A]

/-- Real cylinder probability $\mu(w)$ of a consecutive word $w \in \mathcal{A}^\ell$. -/
noncomputable def cylProb (μ : ProbabilityMeasure (ℤ → A)) (w : List A) : ℝ :=
  (μ : Measure (ℤ → A)).real (wordCyl 0 w)

lemma cylProb_def (μ : ProbabilityMeasure (ℤ → A)) (w : List A) :
    cylProb μ w = (μ : Measure (ℤ → A)).real (wordCyl 0 w) := rfl

@[simp, grind =] lemma cylProb_nil (μ : ProbabilityMeasure (ℤ → A)) :
    cylProb μ ([] : List A) = 1 := by simp [cylProb, measureReal_def]

lemma cylProb_nonneg (μ : ProbabilityMeasure (ℤ → A)) (w : List A) : 0 ≤ cylProb μ w :=
  measureReal_nonneg

lemma cylProb_le_one (μ : ProbabilityMeasure (ℤ → A)) (w : List A) : cylProb μ w ≤ 1 :=
  measureReal_le_one

lemma cylProb_append_le (μ : ProbabilityMeasure (ℤ → A)) (w : List A) (a : A) :
    cylProb μ (w ++ [a]) ≤ cylProb μ w :=
  measureReal_mono (by rw [wordCyl_append_singleton]; exact Set.inter_subset_left)

end CylProbBasic

section CylProbDiscrete
variable [MeasurableSpace A] [DiscreteMeasurableSpace A]

lemma measureReal_wordCyl_eq_cylProb {μ : ProbabilityMeasure (ℤ → A)}
    (hT : IsTransInvariant μ) (x₀ : ℤ) (w : List A) :
    (μ : Measure (ℤ → A)).real (wordCyl x₀ w) = cylProb μ w := by
  have hpre : shift1D x₀ ⁻¹' wordCyl 0 w = wordCyl x₀ w := by
    simpa using preimage_shift1D_wordCyl x₀ 0 w
  simp only [cylProb, measureReal_def]
  rw [← hpre, hT.measure_preimage_shift1D x₀ (measurableSet_wordCyl 0 w)]

/-- Reversal symmetry $\mu(w^{\mathrm{rev}}) = \mu(w)$ for $\mu \in \mathcal{M}$. -/
lemma cylProb_reverse {μ : ProbabilityMeasure (ℤ → A)}
    (hTR : IsTransReflInvariant μ) (w : List A) : cylProb μ w.reverse = cylProb μ w := by
  rw [← measureReal_wordCyl_eq_cylProb hTR.1 (-((w.length : ℤ) - 1)) w.reverse,
    cylProb, measureReal_def, measureReal_def, ← preimage_reflect1D_wordCyl w,
    hTR.2.measure_preimage_reflect1D (measurableSet_wordCyl 0 w)]

lemma cylProb_cons_le {μ : ProbabilityMeasure (ℤ → A)}
    (hT : IsTransInvariant μ) (a : A) (w : List A) : cylProb μ (a :: w) ≤ cylProb μ w := by
  rw [← measureReal_wordCyl_eq_cylProb hT 1 w, cylProb]
  exact measureReal_mono (by rw [wordCyl_cons]; exact Set.inter_subset_right)

section FiniteAlphabet
variable [Fintype A]

private lemma measureReal_inter_coord_partition (μ : ProbabilityMeasure (ℤ → A))
    {s : Set (ℤ → A)} (hs : MeasurableSet s) (x : ℤ) :
    (μ : Measure (ℤ → A)).real s =
      ∑ a : A, (μ : Measure (ℤ → A)).real (s ∩ {η | η x = a}) := by
  classical
  conv_lhs => rw [show s = ⋃ a : A, (s ∩ {η | η x = a}) by ext η; simp]
  refine measureReal_iUnion_fintype
    (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2))
    (fun a ↦ hs.inter ?_)
  change MeasurableSet ((fun η : ℤ → A ↦ η x) ⁻¹' {a})
  exact measurable_pi_apply x (MeasurableSet.of_discrete (s := {a}))

/-- Partition of unity $\sum_{a \in \mathcal{A}} \mu(a) = 1$ on single-letter cylinders. -/
lemma sum_cylProb_singleton (μ : ProbabilityMeasure (ℤ → A)) :
    ∑ a : A, cylProb μ [a] = 1 := by
  have h := measureReal_inter_coord_partition μ MeasurableSet.univ 0
  have huniv : (μ : Measure (ℤ → A)).real Set.univ = 1 := by simp [measureReal_def]
  rw [huniv] at h
  simp only [Set.univ_inter] at h
  simpa only [cylProb, wordCyl_singleton] using h.symm

/-- Left marginalization identity $\mu(w) = \sum_{a \in \mathcal{A}} \mu(a w)$ for
translation-invariant $\mu$. -/
theorem cylProb_eq_sum_cons {μ : ProbabilityMeasure (ℤ → A)}
    (hT : IsTransInvariant μ) (w : List A) : cylProb μ w = ∑ a : A, cylProb μ (a :: w) := by
  rw [← measureReal_wordCyl_eq_cylProb hT 1 w,
    measureReal_inter_coord_partition μ (measurableSet_wordCyl 1 w) 0]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [cylProb, wordCyl_cons, zero_add, Set.inter_comm]

/-- Right marginalization identity $\mu(w) = \sum_{a \in \mathcal{A}} \mu(w a)$. -/
theorem cylProb_eq_sum_append (μ : ProbabilityMeasure (ℤ → A)) (w : List A) :
    cylProb μ w = ∑ a : A, cylProb μ (w ++ [a]) := by
  rw [cylProb, measureReal_inter_coord_partition μ (measurableSet_wordCyl 0 w) (w.length : ℤ)]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [cylProb, wordCyl_append_singleton, zero_add]

end FiniteAlphabet
end CylProbDiscrete

/-- Left three-state marginalization $\mu(w) = \mu(W w) + \mu(D w) + \mu(L w)$ (Lemma 8.1). -/
theorem cylProb_eq_add_cons {μ : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hT : IsTransInvariant μ) (w : List EnvelopeState) :
    cylProb μ w = cylProb μ (.W :: w) + cylProb μ (.D :: w) + cylProb μ (.L :: w) := by
  rw [cylProb_eq_sum_cons hT w, EnvelopeState.sum_univ]

/-- Right three-state marginalization $\mu(w) = \mu(w W) + \mu(w D) + \mu(w L)$ (Lemma 8.1). -/
theorem cylProb_eq_add_append (μ : ProbabilityMeasure (ℤ → EnvelopeState))
    (w : List EnvelopeState) :
    cylProb μ w = cylProb μ (w ++ [.W]) + cylProb μ (w ++ [.D]) + cylProb μ (w ++ [.L]) := by
  rw [cylProb_eq_sum_append μ w, EnvelopeState.sum_univ]

section StepCylProb

private lemma sum_fin_zero {B M : Type*} [Fintype B] [AddCommMonoid M] (f : (Fin 0 → B) → M) :
    (∑ b : Fin 0 → B, f b) = f ![] := Fintype.sum_subsingleton f ![]

private lemma sum_fin_succ {B M : Type*} [Fintype B] [AddCommMonoid M] {n : ℕ}
    (f : (Fin (n + 1) → B) → M) :
    (∑ b : Fin (n + 1) → B, f b) = ∑ b₀ : B, ∑ b' : Fin n → B, f (Fin.cons b₀ b') := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ ↦ B)).symm _ _ fun b ↦ by simp

private lemma pairwise_disjoint_wordCyl_ofFn (m : ℕ) :
    Pairwise (Disjoint on fun b : Fin m → A ↦ wordCyl 0 (List.ofFn b)) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <| funext fun j ↦ by
    simpa using (h₁ ⟨j.1, by simp [j.2]⟩).symm.trans (h₂ ⟨j.1, by simp [j.2]⟩)

variable [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

private lemma nextMeasure_wordCyl_ofFn (F : OneDimPCA A) (η : ℤ → A) {n : ℕ} (a : Fin n → A) :
    F.nextMeasure η (wordCyl 0 (List.ofFn a)) =
      ENNReal.ofReal (∏ j : Fin n, F.φ (η (j : ℤ)) (η ((j : ℤ) + 1)) (a j)) := by
  classical
  by_cases hn : n = 0
  · subst hn; simp [List.ofFn_zero, wordCyl_nil]
  let emb : Fin n ↪ ℤ := ⟨fun j ↦ (j : ℤ), fun _ _ h ↦ Fin.ext (Int.ofNat.inj h)⟩
  let s : Finset ℤ := Finset.univ.map emb
  let b' : ℤ → A := fun x ↦
    if h : ∃ j : Fin n, (j : ℤ) = x then a h.choose else a ⟨0, Nat.pos_of_ne_zero hn⟩
  have hb'_eval : ∀ j : Fin n, b' (j : ℤ) = a j := fun j ↦ by
    have hex : ∃ k : Fin n, (k : ℤ) = (j : ℤ) := ⟨j, rfl⟩
    simp only [b', hex, ↓reduceDIte]
    exact congrArg a (Fin.ext (Int.ofNat.inj hex.choose_spec))
  have hset : wordCyl 0 (List.ofFn a) = (s : Set ℤ).pi (fun x ↦ {b' x}) := by
    ext ξ
    simp only [mem_wordCyl_iff, zero_add, Set.mem_pi, Finset.mem_coe, s, Finset.mem_map,
      Finset.mem_univ, true_and, Set.mem_singleton_iff]
    constructor
    · rintro h x ⟨j, rfl⟩
      change ξ (j : ℤ) = b' (j : ℤ)
      rw [hb'_eval j]
      simpa using h ⟨j.1, by simp [j.2]⟩
    · intro h ⟨j, hj⟩
      have hj' : j < n := by simpa using hj
      have hmem := h (j : ℤ) ⟨⟨j, hj'⟩, rfl⟩
      rw [hb'_eval ⟨j, hj'⟩] at hmem
      simpa using hmem
  rw [hset, F.nextMeasure_pi_singleton, Finset.prod_map]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by
    change F.φ (η (j : ℤ)) (η ((j : ℤ) + 1)) (b' (j : ℤ)) = _
    rw [hb'_eval j]

private lemma lintegral_sum_univ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (g : ι → Ω → ℝ≥0∞) (hg : ∀ b, Measurable (g b)) :
    ∫⁻ η, (∑ b : ι, g b η) ∂μ = ∑ b : ι, ∫⁻ η, g b η ∂μ := by
  classical
  have h : ∀ s : Finset ι, ∫⁻ η, (∑ b ∈ s, g b η) ∂μ = ∑ b ∈ s, ∫⁻ η, g b η ∂μ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left (hg a), ih]
  exact h Finset.univ

/-- Pushforward expansion of consecutive cylinder probabilities under one step of a 1D `{0, 1}`
PCA (Lemma 8.2): $(F\mu)(a_0 \cdots a_{n-1}) = \sum_{b \in \mathcal{A}^{n+1}}
\left(\prod_{j=0}^{n-1} \varphi(b_j, b_{j+1}, a_j)\right) \mu(b_0 \cdots b_n)$. -/
theorem cylProb_step_ofFn (F : OneDimPCA A) (μ : ProbabilityMeasure (ℤ → A))
    {n : ℕ} (a : Fin n → A) :
    cylProb (F.step μ) (List.ofFn a) =
      ∑ b : Fin (n + 1) → A,
        (∏ j : Fin n, F.φ (b j.castSucc) (b j.succ) (a j)) * cylProb μ (List.ofFn b) := by
  classical
  let S : (Fin (n + 1) → A) → Set (ℤ → A) := fun b ↦ wordCyl 0 (List.ofFn b)
  let c : (Fin (n + 1) → A) → ℝ≥0∞ := fun b ↦
    ENNReal.ofReal (∏ j : Fin n, F.φ (b j.castSucc) (b j.succ) (a j))
  have hS_meas : ∀ b, MeasurableSet (S b) := fun b ↦ measurableSet_wordCyl 0 (List.ofFn b)
  have hS_disj : Pairwise (Disjoint on S) := pairwise_disjoint_wordCyl_ofFn (n + 1)
  have hfn_eq : ∀ η : ℤ → A, F.nextMeasure η (wordCyl 0 (List.ofFn a)) =
      ∑ b : Fin (n + 1) → A, (S b).indicator (fun _ ↦ c b) η := fun η ↦ by
    let b₀ : Fin (n + 1) → A := fun k ↦ η (k : ℤ)
    have hmem : η ∈ S b₀ := fun ⟨i, hi⟩ ↦ by
      rw [zero_add]; exact (List.getElem_ofFn (f := b₀) hi).symm
    rw [Finset.sum_eq_single b₀]
    · rw [Set.indicator_of_mem hmem, nextMeasure_wordCyl_ofFn F η a]
      simp only [c, b₀, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    · exact fun b _ hne ↦
        Set.indicator_of_notMem (fun hb ↦ Set.disjoint_left.mp (hS_disj hne.symm) hmem hb) _
    · exact fun habs ↦ absurd (Finset.mem_univ b₀) habs
  have hstep : (F.step μ : Measure (ℤ → A)) (wordCyl 0 (List.ofFn a)) =
      ∑ b : Fin (n + 1) → A, c b * (μ : Measure (ℤ → A)) (S b) := by
    rw [F.step_apply μ (measurableSet_wordCyl 0 (List.ofFn a))]
    simp_rw [hfn_eq]
    rw [lintegral_sum_univ _ _ (fun b ↦ measurable_const.indicator (hS_meas b))]
    exact Finset.sum_congr rfl fun b _ ↦ lintegral_indicator_const (hS_meas b) (c b)
  rw [cylProb, measureReal_def, hstep,
    ENNReal.toReal_sum (fun b _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ F.φ_nonneg _ _ _)]
  rfl

/-- Explicit 1-letter pushforward expansion $(F\mu)(a_0) = \sum_{b_0, b_1} \varphi(b_0, b_1, a_0)
\mu(b_0 b_1)$. -/
theorem cylProb_step_singleton (F : OneDimPCA A) (μ : ProbabilityMeasure (ℤ → A)) (a₀ : A) :
    cylProb (F.step μ) [a₀] = ∑ b₀ : A, ∑ b₁ : A, F.φ b₀ b₁ a₀ * cylProb μ [b₀, b₁] := by
  change cylProb (F.step μ) (List.ofFn ![a₀]) = _
  rw [cylProb_step_ofFn]
  simp only [sum_fin_succ, sum_fin_zero, Fin.prod_univ_one]
  rfl

/-- Explicit 2-letter pushforward expansion $(F\mu)(a_0 a_1)$. -/
theorem cylProb_step_pair (F : OneDimPCA A) (μ : ProbabilityMeasure (ℤ → A)) (a₀ a₁ : A) :
    cylProb (F.step μ) [a₀, a₁] =
      ∑ b₀ : A, ∑ b₁ : A, ∑ b₂ : A,
        (F.φ b₀ b₁ a₀ * F.φ b₁ b₂ a₁) * cylProb μ [b₀, b₁, b₂] := by
  change cylProb (F.step μ) (List.ofFn ![a₀, a₁]) = _
  rw [cylProb_step_ofFn]
  simp only [sum_fin_succ, sum_fin_zero, Fin.prod_univ_two]
  rfl

/-- Explicit 3-letter pushforward expansion $(F\mu)(a_0 a_1 a_2)$. -/
theorem cylProb_step_triple (F : OneDimPCA A) (μ : ProbabilityMeasure (ℤ → A)) (a₀ a₁ a₂ : A) :
    cylProb (F.step μ) [a₀, a₁, a₂] =
      ∑ b₀ : A, ∑ b₁ : A, ∑ b₂ : A, ∑ b₃ : A,
        (F.φ b₀ b₁ a₀ * F.φ b₁ b₂ a₁ * F.φ b₂ b₃ a₂) * cylProb μ [b₀, b₁, b₂, b₃] := by
  change cylProb (F.step μ) (List.ofFn ![a₀, a₁, a₂]) = _
  rw [cylProb_step_ofFn]
  simp only [sum_fin_succ, sum_fin_zero, Fin.prod_univ_three]
  rfl

/-- Explicit 4-letter pushforward expansion $(F\mu)(a_0 a_1 a_2 a_3)$. -/
theorem cylProb_step_quad (F : OneDimPCA A) (μ : ProbabilityMeasure (ℤ → A)) (a₀ a₁ a₂ a₃ : A) :
    cylProb (F.step μ) [a₀, a₁, a₂, a₃] =
      ∑ b₀ : A, ∑ b₁ : A, ∑ b₂ : A, ∑ b₃ : A, ∑ b₄ : A,
        (F.φ b₀ b₁ a₀ * F.φ b₁ b₂ a₁ * F.φ b₂ b₃ a₂ * F.φ b₃ b₄ a₃) *
          cylProb μ [b₀, b₁, b₂, b₃, b₄] := by
  change cylProb (F.step μ) (List.ofFn ![a₀, a₁, a₂, a₃]) = _
  rw [cylProb_step_ofFn]
  simp only [sum_fin_succ, sum_fin_zero, Fin.prod_univ_four]
  rfl

end StepCylProb
end ShiftReflectAndCylinders

/-! ### 2. Specific Percolation-Game PCAs, Parameter Reductions, and Dobrushin Regimes -/

/-- Local stochastic transition matrix $\widehat{\varphi}_{p,q,r}$ of $\widehat{G}_{p,q,r}$. -/
def genEnvTrans (p q r : ℝ) : EnvelopeState → EnvelopeState → EnvelopeState → ℝ
  | .W, .W, .W => p | .W, .W, .D => 0 | .W, .W, .L => 1 - p
  | .W, .L, .W => p + (1 - p - q) * (1 - r) | .W, .L, .D => 0
  | .W, .L, .L => q + (1 - p - q) * r
  | .L, .W, .W => p + (1 - p - q) * (1 - r) | .L, .W, .D => 0
  | .L, .W, .L => q + (1 - p - q) * r
  | .L, .L, .W => p + (1 - p - q) * (1 - r ^ 2) | .L, .L, .D => 0
  | .L, .L, .L => q + (1 - p - q) * r ^ 2
  | .W, .D, .W => p | .W, .D, .D => (1 - p - q) * (1 - r)
  | .W, .D, .L => (1 - p - q) * r + q
  | .D, .W, .W => p | .D, .W, .D => (1 - p - q) * (1 - r)
  | .D, .W, .L => (1 - p - q) * r + q
  | .L, .D, .W => p + (1 - p - q) * (1 - r) | .L, .D, .D => (1 - p - q) * r * (1 - r)
  | .L, .D, .L => q + (1 - p - q) * r ^ 2
  | .D, .L, .W => p + (1 - p - q) * (1 - r) | .D, .L, .D => (1 - p - q) * r * (1 - r)
  | .D, .L, .L => q + (1 - p - q) * r ^ 2
  | .D, .D, .W => p | .D, .D, .D => (1 - p - q) * (1 - r ^ 2)
  | .D, .D, .L => q + (1 - p - q) * r ^ 2

@[simp, grind =] lemma genEnvTrans_W_W_W (p q r : ℝ) : genEnvTrans p q r .W .W .W = p := rfl
@[simp, grind =] lemma genEnvTrans_W_W_D (p q r : ℝ) : genEnvTrans p q r .W .W .D = 0 := rfl
@[simp, grind =] lemma genEnvTrans_W_W_L (p q r : ℝ) : genEnvTrans p q r .W .W .L = 1 - p := rfl
@[simp, grind =] lemma genEnvTrans_W_L_W (p q r : ℝ) :
    genEnvTrans p q r .W .L .W = p + (1 - p - q) * (1 - r) := rfl
@[simp, grind =] lemma genEnvTrans_W_L_D (p q r : ℝ) : genEnvTrans p q r .W .L .D = 0 := rfl
@[simp, grind =] lemma genEnvTrans_W_L_L (p q r : ℝ) :
    genEnvTrans p q r .W .L .L = q + (1 - p - q) * r := rfl
@[simp, grind =] lemma genEnvTrans_L_W_W (p q r : ℝ) :
    genEnvTrans p q r .L .W .W = p + (1 - p - q) * (1 - r) := rfl
@[simp, grind =] lemma genEnvTrans_L_W_D (p q r : ℝ) : genEnvTrans p q r .L .W .D = 0 := rfl
@[simp, grind =] lemma genEnvTrans_L_W_L (p q r : ℝ) :
    genEnvTrans p q r .L .W .L = q + (1 - p - q) * r := rfl
@[simp, grind =] lemma genEnvTrans_L_L_W (p q r : ℝ) :
    genEnvTrans p q r .L .L .W = p + (1 - p - q) * (1 - r ^ 2) := rfl
@[simp, grind =] lemma genEnvTrans_L_L_D (p q r : ℝ) : genEnvTrans p q r .L .L .D = 0 := rfl
@[simp, grind =] lemma genEnvTrans_L_L_L (p q r : ℝ) :
    genEnvTrans p q r .L .L .L = q + (1 - p - q) * r ^ 2 := rfl
@[simp, grind =] lemma genEnvTrans_W_D_W (p q r : ℝ) : genEnvTrans p q r .W .D .W = p := rfl
@[simp, grind =] lemma genEnvTrans_W_D_D (p q r : ℝ) :
    genEnvTrans p q r .W .D .D = (1 - p - q) * (1 - r) := rfl
@[simp, grind =] lemma genEnvTrans_W_D_L (p q r : ℝ) :
    genEnvTrans p q r .W .D .L = (1 - p - q) * r + q := rfl
@[simp, grind =] lemma genEnvTrans_D_W_W (p q r : ℝ) : genEnvTrans p q r .D .W .W = p := rfl
@[simp, grind =] lemma genEnvTrans_D_W_D (p q r : ℝ) :
    genEnvTrans p q r .D .W .D = (1 - p - q) * (1 - r) := rfl
@[simp, grind =] lemma genEnvTrans_D_W_L (p q r : ℝ) :
    genEnvTrans p q r .D .W .L = (1 - p - q) * r + q := rfl
@[simp, grind =] lemma genEnvTrans_L_D_W (p q r : ℝ) :
    genEnvTrans p q r .L .D .W = p + (1 - p - q) * (1 - r) := rfl
@[simp, grind =] lemma genEnvTrans_L_D_D (p q r : ℝ) :
    genEnvTrans p q r .L .D .D = (1 - p - q) * r * (1 - r) := rfl
@[simp, grind =] lemma genEnvTrans_L_D_L (p q r : ℝ) :
    genEnvTrans p q r .L .D .L = q + (1 - p - q) * r ^ 2 := rfl
@[simp, grind =] lemma genEnvTrans_D_L_W (p q r : ℝ) :
    genEnvTrans p q r .D .L .W = p + (1 - p - q) * (1 - r) := rfl
@[simp, grind =] lemma genEnvTrans_D_L_D (p q r : ℝ) :
    genEnvTrans p q r .D .L .D = (1 - p - q) * r * (1 - r) := rfl
@[simp, grind =] lemma genEnvTrans_D_L_L (p q r : ℝ) :
    genEnvTrans p q r .D .L .L = q + (1 - p - q) * r ^ 2 := rfl
@[simp, grind =] lemma genEnvTrans_D_D_W (p q r : ℝ) : genEnvTrans p q r .D .D .W = p := rfl
@[simp, grind =] lemma genEnvTrans_D_D_D (p q r : ℝ) :
    genEnvTrans p q r .D .D .D = (1 - p - q) * (1 - r ^ 2) := rfl
@[simp, grind =] lemma genEnvTrans_D_D_L (p q r : ℝ) :
    genEnvTrans p q r .D .D .L = q + (1 - p - q) * r ^ 2 := rfl

lemma genEnvTrans_comm (p q r : ℝ) (a₀ a₁ b : EnvelopeState) :
    genEnvTrans p q r a₀ a₁ b = genEnvTrans p q r a₁ a₀ b := by
  cases a₀ <;> cases a₁ <;> cases b <;> rfl

lemma genEnvTrans_nonneg {p q r : ℝ} (h : GenProbBounds p q r) (a₀ a₁ b : EnvelopeState) :
    0 ≤ genEnvTrans p q r a₀ a₁ b := by
  have hp := h.p_nonneg; have hq := h.q_nonneg; have hp1 := h.p_le_one
  have hpq := h.one_sub_p_sub_q_nonneg; have hr := h.r_nonneg; have hr1 := h.one_sub_r_nonneg
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [h.r_le_one, hr]
  cases a₀ <;> cases a₁ <;> cases b <;> simp only [genEnvTrans_W_W_W, genEnvTrans_W_W_D,
    genEnvTrans_W_W_L, genEnvTrans_W_L_W, genEnvTrans_W_L_D, genEnvTrans_W_L_L, genEnvTrans_L_W_W,
    genEnvTrans_L_W_D, genEnvTrans_L_W_L, genEnvTrans_L_L_W, genEnvTrans_L_L_D, genEnvTrans_L_L_L,
    genEnvTrans_W_D_W, genEnvTrans_W_D_D, genEnvTrans_W_D_L, genEnvTrans_D_W_W, genEnvTrans_D_W_D,
    genEnvTrans_D_W_L, genEnvTrans_L_D_W, genEnvTrans_L_D_D, genEnvTrans_L_D_L, genEnvTrans_D_L_W,
    genEnvTrans_D_L_D, genEnvTrans_D_L_L, genEnvTrans_D_D_W, genEnvTrans_D_D_D, genEnvTrans_D_D_L]
    <;> positivity

lemma genEnvTrans_sum_one (p q r : ℝ) (a₀ a₁ : EnvelopeState) :
    ∑ b : EnvelopeState, genEnvTrans p q r a₀ a₁ b = 1 := by
  rw [EnvelopeState.sum_univ]; cases a₀ <;> cases a₁ <;> simp <;> ring

/-- Local stochastic transition matrix $\varphi_{p,q,r}$ of the elementary PCA $G_{p,q,r}$. -/
def genBaseTrans (p q r : ℝ) (a₀ a₁ b : GameState) : ℝ :=
  genEnvTrans p q r a₀.toEnvelope a₁.toEnvelope b.toEnvelope

@[simp, grind =] lemma genBaseTrans_apply (p q r : ℝ) (a₀ a₁ b : GameState) :
    genBaseTrans p q r a₀ a₁ b = genEnvTrans p q r a₀.toEnvelope a₁.toEnvelope b.toEnvelope := rfl

lemma genBaseTrans_nonneg {p q r : ℝ} (h : GenProbBounds p q r) (a₀ a₁ b : GameState) :
    0 ≤ genBaseTrans p q r a₀ a₁ b :=
  genEnvTrans_nonneg h a₀.toEnvelope a₁.toEnvelope b.toEnvelope

lemma genBaseTrans_sum_one (p q r : ℝ) (a₀ a₁ : GameState) :
    ∑ b : GameState, genBaseTrans p q r a₀ a₁ b = 1 := by
  rw [GameState.sum_univ]; cases a₀ <;> cases a₁ <;> simp <;> ring

/-- Envelope 1D PCA $\widehat{G}_{p,q,r}$ on $\{L, D, W\}^{\mathbb{Z}}$. -/
def genEnvPCA (p q r : ℝ) (h : GenProbBounds p q r) : OneDimPCA EnvelopeState where
  φ := genEnvTrans p q r
  φ_nonneg := by exact genEnvTrans_nonneg h
  φ_sum_one := by exact genEnvTrans_sum_one p q r

@[simp, grind =] lemma genEnvPCA_φ (p q r : ℝ) (h : GenProbBounds p q r) :
    (genEnvPCA p q r h).φ = genEnvTrans p q r := rfl

/-- Elementary 1D PCA $G_{p,q,r}$ on $\{L, W\}^{\mathbb{Z}}$. -/
def genBasePCA (p q r : ℝ) (h : GenProbBounds p q r) : OneDimPCA GameState where
  φ := genBaseTrans p q r
  φ_nonneg := by exact genBaseTrans_nonneg h
  φ_sum_one := by exact genBaseTrans_sum_one p q r

@[simp, grind =] lemma genBasePCA_φ (p q r : ℝ) (h : GenProbBounds p q r) :
    (genBasePCA p q r h).φ = genBaseTrans p q r := rfl

/-- Local stochastic transition matrix $\widehat{\varphi}_{r',s'}$ of $\widehat{E}_{r',s'}$. -/
def bondEnvTrans (r' s' : ℝ) : EnvelopeState → EnvelopeState → EnvelopeState → ℝ
  | .W, .W, .W => 2 * s' - s' ^ 2 | .W, .W, .D => 0 | .W, .W, .L => (1 - s') ^ 2
  | .W, .L, .W => 1 - r' + r' * s' | .W, .L, .D => 0 | .W, .L, .L => r' - r' * s'
  | .L, .W, .W => 1 - r' + r' * s' | .L, .W, .D => 0 | .L, .W, .L => r' - r' * s'
  | .L, .L, .W => 1 - r' ^ 2 | .L, .L, .D => 0 | .L, .L, .L => r' ^ 2
  | .W, .D, .W => 2 * s' - s' ^ 2 | .W, .D, .D => (1 - s') * (1 - r' - s')
  | .W, .D, .L => r' * (1 - s')
  | .D, .W, .W => 2 * s' - s' ^ 2 | .D, .W, .D => (1 - s') * (1 - r' - s')
  | .D, .W, .L => r' * (1 - s')
  | .L, .D, .W => 1 - r' + r' * s' | .L, .D, .D => r' * (1 - r' - s') | .L, .D, .L => r' ^ 2
  | .D, .L, .W => 1 - r' + r' * s' | .D, .L, .D => r' * (1 - r' - s') | .D, .L, .L => r' ^ 2
  | .D, .D, .W => 2 * s' - s' ^ 2 | .D, .D, .D => (1 - r' - s') * (1 + r' - s')
  | .D, .D, .L => r' ^ 2

@[simp, grind =] lemma bondEnvTrans_W_W_W (r' s' : ℝ) :
    bondEnvTrans r' s' .W .W .W = 2 * s' - s' ^ 2 := rfl
@[simp, grind =] lemma bondEnvTrans_W_W_D (r' s' : ℝ) : bondEnvTrans r' s' .W .W .D = 0 := rfl
@[simp, grind =] lemma bondEnvTrans_W_W_L (r' s' : ℝ) :
    bondEnvTrans r' s' .W .W .L = (1 - s') ^ 2 := rfl
@[simp, grind =] lemma bondEnvTrans_W_L_W (r' s' : ℝ) :
    bondEnvTrans r' s' .W .L .W = 1 - r' + r' * s' := rfl
@[simp, grind =] lemma bondEnvTrans_W_L_D (r' s' : ℝ) : bondEnvTrans r' s' .W .L .D = 0 := rfl
@[simp, grind =] lemma bondEnvTrans_W_L_L (r' s' : ℝ) :
    bondEnvTrans r' s' .W .L .L = r' - r' * s' := rfl
@[simp, grind =] lemma bondEnvTrans_L_W_W (r' s' : ℝ) :
    bondEnvTrans r' s' .L .W .W = 1 - r' + r' * s' := rfl
@[simp, grind =] lemma bondEnvTrans_L_W_D (r' s' : ℝ) : bondEnvTrans r' s' .L .W .D = 0 := rfl
@[simp, grind =] lemma bondEnvTrans_L_W_L (r' s' : ℝ) :
    bondEnvTrans r' s' .L .W .L = r' - r' * s' := rfl
@[simp, grind =] lemma bondEnvTrans_L_L_W (r' s' : ℝ) :
    bondEnvTrans r' s' .L .L .W = 1 - r' ^ 2 := rfl
@[simp, grind =] lemma bondEnvTrans_L_L_D (r' s' : ℝ) : bondEnvTrans r' s' .L .L .D = 0 := rfl
@[simp, grind =] lemma bondEnvTrans_L_L_L (r' s' : ℝ) :
    bondEnvTrans r' s' .L .L .L = r' ^ 2 := rfl
@[simp, grind =] lemma bondEnvTrans_W_D_W (r' s' : ℝ) :
    bondEnvTrans r' s' .W .D .W = 2 * s' - s' ^ 2 := rfl
@[simp, grind =] lemma bondEnvTrans_W_D_D (r' s' : ℝ) :
    bondEnvTrans r' s' .W .D .D = (1 - s') * (1 - r' - s') := rfl
@[simp, grind =] lemma bondEnvTrans_W_D_L (r' s' : ℝ) :
    bondEnvTrans r' s' .W .D .L = r' * (1 - s') := rfl
@[simp, grind =] lemma bondEnvTrans_D_W_W (r' s' : ℝ) :
    bondEnvTrans r' s' .D .W .W = 2 * s' - s' ^ 2 := rfl
@[simp, grind =] lemma bondEnvTrans_D_W_D (r' s' : ℝ) :
    bondEnvTrans r' s' .D .W .D = (1 - s') * (1 - r' - s') := rfl
@[simp, grind =] lemma bondEnvTrans_D_W_L (r' s' : ℝ) :
    bondEnvTrans r' s' .D .W .L = r' * (1 - s') := rfl
@[simp, grind =] lemma bondEnvTrans_L_D_W (r' s' : ℝ) :
    bondEnvTrans r' s' .L .D .W = 1 - r' + r' * s' := rfl
@[simp, grind =] lemma bondEnvTrans_L_D_D (r' s' : ℝ) :
    bondEnvTrans r' s' .L .D .D = r' * (1 - r' - s') := rfl
@[simp, grind =] lemma bondEnvTrans_L_D_L (r' s' : ℝ) :
    bondEnvTrans r' s' .L .D .L = r' ^ 2 := rfl
@[simp, grind =] lemma bondEnvTrans_D_L_W (r' s' : ℝ) :
    bondEnvTrans r' s' .D .L .W = 1 - r' + r' * s' := rfl
@[simp, grind =] lemma bondEnvTrans_D_L_D (r' s' : ℝ) :
    bondEnvTrans r' s' .D .L .D = r' * (1 - r' - s') := rfl
@[simp, grind =] lemma bondEnvTrans_D_L_L (r' s' : ℝ) :
    bondEnvTrans r' s' .D .L .L = r' ^ 2 := rfl
@[simp, grind =] lemma bondEnvTrans_D_D_W (r' s' : ℝ) :
    bondEnvTrans r' s' .D .D .W = 2 * s' - s' ^ 2 := rfl
@[simp, grind =] lemma bondEnvTrans_D_D_D (r' s' : ℝ) :
    bondEnvTrans r' s' .D .D .D = (1 - r' - s') * (1 + r' - s') := rfl
@[simp, grind =] lemma bondEnvTrans_D_D_L (r' s' : ℝ) :
    bondEnvTrans r' s' .D .D .L = r' ^ 2 := rfl

lemma bondEnvTrans_comm (r' s' : ℝ) (a₀ a₁ b : EnvelopeState) :
    bondEnvTrans r' s' a₀ a₁ b = bondEnvTrans r' s' a₁ a₀ b := by
  cases a₀ <;> cases a₁ <;> cases b <;> rfl

lemma bondEnvTrans_nonneg {r' s' : ℝ} (h : BondProbBounds r' s') (a₀ a₁ b : EnvelopeState) :
    0 ≤ bondEnvTrans r' s' a₀ a₁ b := by
  have hr := h.r'_nonneg; have hs := h.s'_nonneg; have hr1 := h.r'_le_one
  have hs1 := h.s'_le_one; have hrs := h.one_sub_add_nonneg
  cases a₀ <;> cases a₁ <;> cases b <;> simp only [bondEnvTrans_W_W_W, bondEnvTrans_W_W_D,
    bondEnvTrans_W_W_L, bondEnvTrans_W_L_W, bondEnvTrans_W_L_D, bondEnvTrans_W_L_L,
    bondEnvTrans_L_W_W, bondEnvTrans_L_W_D, bondEnvTrans_L_W_L, bondEnvTrans_L_L_W,
    bondEnvTrans_L_L_D, bondEnvTrans_L_L_L, bondEnvTrans_W_D_W, bondEnvTrans_W_D_D,
    bondEnvTrans_W_D_L, bondEnvTrans_D_W_W, bondEnvTrans_D_W_D, bondEnvTrans_D_W_L,
    bondEnvTrans_L_D_W, bondEnvTrans_L_D_D, bondEnvTrans_L_D_L, bondEnvTrans_D_L_W,
    bondEnvTrans_D_L_D, bondEnvTrans_D_L_L, bondEnvTrans_D_D_W, bondEnvTrans_D_D_D,
    bondEnvTrans_D_D_L] <;> nlinarith

lemma bondEnvTrans_sum_one (r' s' : ℝ) (a₀ a₁ : EnvelopeState) :
    ∑ b : EnvelopeState, bondEnvTrans r' s' a₀ a₁ b = 1 := by
  rw [EnvelopeState.sum_univ]; cases a₀ <;> cases a₁ <;> simp <;> ring

/-- Local stochastic transition matrix $\varphi_{r',s'}$ of the elementary PCA $E_{r',s'}$. -/
def bondBaseTrans (r' s' : ℝ) (a₀ a₁ b : GameState) : ℝ :=
  bondEnvTrans r' s' a₀.toEnvelope a₁.toEnvelope b.toEnvelope

@[simp, grind =] lemma bondBaseTrans_apply (r' s' : ℝ) (a₀ a₁ b : GameState) :
    bondBaseTrans r' s' a₀ a₁ b =
      bondEnvTrans r' s' a₀.toEnvelope a₁.toEnvelope b.toEnvelope := rfl

lemma bondBaseTrans_nonneg {r' s' : ℝ} (h : BondProbBounds r' s') (a₀ a₁ b : GameState) :
    0 ≤ bondBaseTrans r' s' a₀ a₁ b :=
  bondEnvTrans_nonneg h a₀.toEnvelope a₁.toEnvelope b.toEnvelope

lemma bondBaseTrans_sum_one (r' s' : ℝ) (a₀ a₁ : GameState) :
    ∑ b : GameState, bondBaseTrans r' s' a₀ a₁ b = 1 := by
  rw [GameState.sum_univ]
  cases a₀ <;> cases a₁ <;> simp only [bondBaseTrans_apply, GameState.toEnvelope_L,
    GameState.toEnvelope_W, bondEnvTrans_L_L_W, bondEnvTrans_L_L_L, bondEnvTrans_L_W_W,
    bondEnvTrans_L_W_L, bondEnvTrans_W_L_W, bondEnvTrans_W_L_L, bondEnvTrans_W_W_W,
    bondEnvTrans_W_W_L] <;> ring

/-- Envelope 1D PCA $\widehat{E}_{r',s'}$ on $\{L, D, W\}^{\mathbb{Z}}$. -/
def bondEnvPCA (r' s' : ℝ) (h : BondProbBounds r' s') : OneDimPCA EnvelopeState where
  φ := bondEnvTrans r' s'
  φ_nonneg := by exact bondEnvTrans_nonneg h
  φ_sum_one := by exact bondEnvTrans_sum_one r' s'

@[simp, grind =] lemma bondEnvPCA_φ (r' s' : ℝ) (h : BondProbBounds r' s') :
    (bondEnvPCA r' s' h).φ = bondEnvTrans r' s' := rfl

/-- Elementary 1D PCA $E_{r',s'}$ on $\{L, W\}^{\mathbb{Z}}$. -/
def bondBasePCA (r' s' : ℝ) (h : BondProbBounds r' s') : OneDimPCA GameState where
  φ := bondBaseTrans r' s'
  φ_nonneg := by exact bondBaseTrans_nonneg h
  φ_sum_one := by exact bondBaseTrans_sum_one r' s'

@[simp, grind =] lemma bondBasePCA_φ (r' s' : ℝ) (h : BondProbBounds r' s') :
    (bondBasePCA r' s' h).φ = bondBaseTrans r' s' := rfl

/-! #### Bond-to-Generalized and Four-Parameter-to-Three-Parameter Reductions -/

/-- Under `BondProbBounds r' s'` with $s' < 1$, $(2s' - {s'}^2, 0, r'/(1 - s'))$ satisfies
`GenProbBounds`. -/
theorem bondProbBounds_to_genProbBounds {r' s' : ℝ}
    (h : BondProbBounds r' s') (hs' : s' < 1) :
    GenProbBounds (2 * s' - s' ^ 2) 0 (r' / (1 - s')) := by
  have hr := h.r'_nonneg; have hs := h.s'_nonneg; have hrs := h.add_le_one
  have h1s : 0 < 1 - s' := sub_pos.mpr hs'
  refine ⟨by nlinarith, le_rfl, by nlinarith [sq_nonneg (1 - s')], div_nonneg hr h1s.le, ?_⟩
  rw [div_le_one h1s]; linarith

/-- Exact algebraic reduction $\widehat{\varphi}_{r',s'} =
\widehat{\varphi}_{2s'-{s'}^2, 0, r'/(1-s')}$ whenever $s' \ne 1$ (Section 3.3). -/
theorem bondEnvTrans_eq_genEnvTrans {r' s' : ℝ} (hs' : s' ≠ 1) (a₀ a₁ b : EnvelopeState) :
    bondEnvTrans r' s' a₀ a₁ b =
      genEnvTrans (2 * s' - s' ^ 2) 0 (r' / (1 - s')) a₀ a₁ b := by
  have h1s : 1 - s' ≠ 0 := sub_ne_zero.mpr hs'.symm
  cases a₀ <;> cases a₁ <;> cases b <;> simp <;> field_simp [h1s] <;> ring

/-- Exact equality $\widehat{E}_{r',s'} = \widehat{G}_{2s'-{s'}^2, 0, r'/(1-s')}$ for $s' < 1$. -/
theorem bondEnvPCA_eq_genEnvPCA {r' s' : ℝ} (h : BondProbBounds r' s') (hs' : s' < 1) :
    bondEnvPCA r' s' h =
      genEnvPCA (2 * s' - s' ^ 2) 0 (r' / (1 - s')) (bondProbBounds_to_genProbBounds h hs') := by
  ext a₀ a₁ b; exact bondEnvTrans_eq_genEnvTrans hs'.ne a₀ a₁ b

/-- Exact equality $E_{r',s'} = G_{2s'-{s'}^2, 0, r'/(1-s')}$ for $s' < 1$. -/
theorem bondBasePCA_eq_genBasePCA {r' s' : ℝ} (h : BondProbBounds r' s') (hs' : s' < 1) :
    bondBasePCA r' s' h =
      genBasePCA (2 * s' - s' ^ 2) 0 (r' / (1 - s')) (bondProbBounds_to_genProbBounds h hs') := by
  ext a₀ a₁ b; exact bondEnvTrans_eq_genEnvTrans hs'.ne a₀.toEnvelope a₁.toEnvelope b.toEnvelope

/-- Effective vertex-trap probability $p = p' + (1 - p' - q')(2s' - {s'}^2)$ of the four-parameter
percolation game with vertex probabilities $(p', q')$ and edge probabilities $(r', s')$
(Section 1.2). -/
def fourParamP (p' q' s' : ℝ) : ℝ := p' + (1 - p' - q') * (2 * s' - s' ^ 2)

/-- Effective edge-trap probability $r = r' / (1 - s')$ of the four-parameter percolation game
(Section 1.2). -/
noncomputable def fourParamR (r' s' : ℝ) : ℝ := r' / (1 - s')

/-- Local envelope transition probabilities of the general four-parameter percolation game in which
each vertex is independently a trap w.p. $p'$, a target w.p. $q'$, or open w.p. $1 - p' - q'$, and
each edge is independently a trap w.p. $r'$, a target w.p. $s'$, or open w.p. $1 - r' - s'$. -/
def fourParamEnvTrans (p' q' r' s' : ℝ) (a₀ a₁ : EnvelopeState) : EnvelopeState → ℝ
  | .W => p' + (1 - p' - q') * bondEnvTrans r' s' a₀ a₁ .W
  | .D => (1 - p' - q') * bondEnvTrans r' s' a₀ a₁ .D
  | .L => q' + (1 - p' - q') * bondEnvTrans r' s' a₀ a₁ .L

@[simp] lemma fourParamEnvTrans_zero_zero (r' s' : ℝ) (a₀ a₁ b : EnvelopeState) :
    fourParamEnvTrans 0 0 r' s' a₀ a₁ b = bondEnvTrans r' s' a₀ a₁ b := by
  cases b <;> simp [fourParamEnvTrans]

/-- Section 1.2 reduction: whenever $s' \ne 1$, the four-parameter envelope transition law with
parameters $(p', q', r', s')$ coincides identically with the three-parameter generalized envelope
transition law $\widehat{\varphi}_{p, q, r}$ at $p = p' + (1 - p' - q')(2s' - {s'}^2)$, $q = q'$,
and $r = r' / (1 - s')$. -/
theorem fourParamEnvTrans_eq_genEnvTrans {p' q' r' s' : ℝ} (hs' : s' ≠ 1)
    (a₀ a₁ b : EnvelopeState) :
    fourParamEnvTrans p' q' r' s' a₀ a₁ b =
      genEnvTrans (fourParamP p' q' s') q' (fourParamR r' s') a₀ a₁ b := by
  have h1s : 1 - s' ≠ 0 := sub_ne_zero.mpr hs'.symm
  cases a₀ <;> cases a₁ <;> cases b <;>
    simp [fourParamEnvTrans, fourParamP, fourParamR] <;> field_simp [h1s] <;> ring

/-! #### Classical Symmetric Elementary PCA Regimes (Dobrushin Comparisons) -/

/-- First classical ergodicity regime `(a)` for a symmetric elementary PCA parameterized by
$(\theta_{W,W}, \theta_{W,L}, \theta_{L,L})$ (Section 3.4). -/
def InDobrushinRegimeA (θWW θWL θLL : ℝ) : Prop :=
  0 < θWW ∧ θWW < 1 ∧ 0 < θWL ∧ θWL < 1 ∧ 0 < θLL ∧ θLL < 1 ∧
    θWW - 2 * θWL < θLL ∧ θWW - 2 * (1 - θWL) < θLL

@[simp, grind =] lemma inDobrushinRegimeA_iff (θWW θWL θLL : ℝ) :
    InDobrushinRegimeA θWW θWL θLL ↔
      0 < θWW ∧ θWW < 1 ∧ 0 < θWL ∧ θWL < 1 ∧ 0 < θLL ∧ θLL < 1 ∧
        θWW - 2 * θWL < θLL ∧ θWW - 2 * (1 - θWL) < θLL := Iff.rfl

/-- Second classical ergodicity regime `(b)` for a symmetric elementary PCA parameterized by
$(\theta_{W,W}, \theta_{W,L}, \theta_{L,L})$ (Section 3.4). -/
def InDobrushinRegimeB (θWW θWL θLL : ℝ) : Prop :=
  max (max |θWW - θWL| |θWW - θLL|) |θWL - θLL| +
      2 * max |θLL - θWL| |θWW - θWL| < 2

@[simp, grind =] lemma inDobrushinRegimeB_iff (θWW θWL θLL : ℝ) :
    InDobrushinRegimeB θWW θWL θLL ↔
      max (max |θWW - θWL| |θWW - θLL|) |θWL - θLL| +
        2 * max |θLL - θWL| |θWW - θWL| < 2 := Iff.rfl

/-- When $s' = 0$, $E_{r', 0}$ has $\theta_{W,W} = 1$, so it never lies in `InDobrushinRegimeA`. -/
theorem not_inDobrushinRegimeA_bond_s'_zero (r' : ℝ) :
    ¬ InDobrushinRegimeA ((1 - 0) ^ 2) (r' * (1 - 0)) (r' ^ 2) := by
  intro h; have hlt := h.2.1; norm_num at hlt

/-- For $E_{r', 0}$ with $0 \le r' \le 1$, `InDobrushinRegimeB` holds iff $r' > \sqrt{2} - 1$. -/
theorem inDobrushinRegimeB_bond_s'_zero_iff {r' : ℝ} (hr₀ : 0 ≤ r') (hr₁ : r' ≤ 1) :
    InDobrushinRegimeB 1 r' (r' ^ 2) ↔ Real.sqrt 2 - 1 < r' := by
  rw [inDobrushinRegimeB_iff]
  have h1 : |1 - r'| = 1 - r' := abs_of_nonneg (by linarith)
  have h2 : |1 - r' ^ 2| = 1 - r' ^ 2 := abs_of_nonneg (by nlinarith)
  have h3 : |r' - r' ^ 2| = r' - r' ^ 2 := abs_of_nonneg (by nlinarith)
  have h4 : |r' ^ 2 - r'| = r' - r' ^ 2 := by rw [abs_sub_comm]; exact h3
  rw [h1, h2, h3, h4, max_eq_right (by nlinarith : 1 - r' ≤ 1 - r' ^ 2),
    max_eq_left (by nlinarith [sq_nonneg (r' - 1 / 2)] : r' - r' ^ 2 ≤ 1 - r' ^ 2),
    max_eq_right (by nlinarith [sq_nonneg (r' - 1)] : r' - r' ^ 2 ≤ 1 - r')]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact ⟨fun _ ↦ by nlinarith [sq_nonneg (r' + 1 - Real.sqrt 2)], fun _ ↦ by nlinarith⟩

/-- Numerical gap $0.157175 < \sqrt{2} - 1$ for regime `(B2)`. -/
theorem bondRegime2_threshold_lt_sqrt_two_sub_one :
    (157175 : ℝ) / 1000000 < Real.sqrt 2 - 1 := by
  have hlt : (1157175 : ℝ) / 1000000 < Real.sqrt 2 :=
    (Real.lt_sqrt (by positivity)).mpr (by norm_num)
  linarith

/-- For $E_{r', r'}$ with $0 < r' < 1/2$, `InDobrushinRegimeA` holds iff $r' > 1 - 1/\sqrt{2}$. -/
theorem inDobrushinRegimeA_bond_diag_iff {r' : ℝ} (hr₀ : 0 < r') (hr₁ : r' < 1 / 2) :
    InDobrushinRegimeA ((1 - r') ^ 2) (r' - r' ^ 2) (r' ^ 2) ↔
      1 - 1 / Real.sqrt 2 < r' := by
  rw [inDobrushinRegimeA_iff]
  have hWW₀ : 0 < (1 - r') ^ 2 := pow_pos (by linarith) 2
  have hWW₁ : (1 - r') ^ 2 < 1 := by nlinarith
  have hWL₀ : 0 < r' - r' ^ 2 := by nlinarith
  have hWL₁ : r' - r' ^ 2 < 1 := by nlinarith [sq_nonneg (r' - 1 / 2)]
  have hLL₀ : 0 < r' ^ 2 := by positivity
  have hLL₁ : r' ^ 2 < 1 := by nlinarith
  have hcond2 : (1 - r') ^ 2 - 2 * (1 - (r' - r' ^ 2)) < r' ^ 2 := by nlinarith
  simp only [hWW₀, hWW₁, hWL₀, hWL₁, hLL₀, hLL₁, hcond2, true_and, and_true]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have h1_pos : 0 < 1 / Real.sqrt 2 := by positivity
  refine ⟨fun _ ↦ by nlinarith [sq_nonneg (1 / Real.sqrt 2 - (1 - r'))], fun _ ↦ ?_⟩
  have hpoly : (1 - r') ^ 2 < (1 / Real.sqrt 2) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  nlinarith

/-- For $E_{r', r'}$ with $0 < r' < 1/2$, `InDobrushinRegimeB` holds iff
$r' > (2 - \sqrt{3})/2$. -/
theorem inDobrushinRegimeB_bond_diag_iff {r' : ℝ} (hr₀ : 0 < r') (hr₁ : r' < 1 / 2) :
    InDobrushinRegimeB ((1 - r') ^ 2) (r' - r' ^ 2) (r' ^ 2) ↔
      (2 - Real.sqrt 3) / 2 < r' := by
  rw [inDobrushinRegimeB_iff]
  have h12 : 0 < 1 - 2 * r' := by linarith
  have ha : |(1 - r') ^ 2 - (r' - r' ^ 2)| = (1 - r') * (1 - 2 * r') := by
    rw [show (1 - r') ^ 2 - (r' - r' ^ 2) = (1 - r') * (1 - 2 * r') by ring]
    exact abs_of_pos (mul_pos (by linarith) h12)
  have hb : |(1 - r') ^ 2 - r' ^ 2| = 1 - 2 * r' := by
    rw [show (1 - r') ^ 2 - r' ^ 2 = 1 - 2 * r' by ring]; exact abs_of_pos h12
  have hc : |(r' - r' ^ 2) - r' ^ 2| = r' * (1 - 2 * r') := by
    rw [show (r' - r' ^ 2) - r' ^ 2 = r' * (1 - 2 * r') by ring]
    exact abs_of_pos (mul_pos hr₀ h12)
  have hd : |r' ^ 2 - (r' - r' ^ 2)| = r' * (1 - 2 * r') := by rw [abs_sub_comm]; exact hc
  rw [ha, hb, hc, hd, max_eq_right (by nlinarith : (1 - r') * (1 - 2 * r') ≤ 1 - 2 * r'),
    max_eq_left (by nlinarith : r' * (1 - 2 * r') ≤ 1 - 2 * r'),
    max_eq_right (by nlinarith : r' * (1 - 2 * r') ≤ (1 - r') * (1 - 2 * r'))]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨fun _ ↦ by nlinarith [sq_nonneg (Real.sqrt 3 - (2 - 2 * r'))], fun _ ↦ ?_⟩
  have hquad : (2 - 2 * r') ^ 2 < Real.sqrt 3 ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  nlinarith

/-- Numerical gap $0.10883 < (2 - \sqrt{3})/2$ for regime `(B3)`. -/
theorem bondRegime3_threshold_lt_two_sub_sqrt_three_div_two :
    (10883 : ℝ) / 100000 < (2 - Real.sqrt 3) / 2 := by
  have hlt : Real.sqrt 3 < (89117 : ℝ) / 50000 :=
    (Real.sqrt_lt' (by positivity)).mpr (by norm_num)
  linarith

end Papers.arxiv_2405_12199
