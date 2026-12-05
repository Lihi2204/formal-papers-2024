module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Orbits of the hyperoctahedral
   group as Euclidean designs", arXiv:2406.04023, https://arxiv.org/abs/2406.04023. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04023.Defs
public import TauCeti.RingTheory.MvPolynomial.Finrank

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Delsarte–Seidel Fisher-Type Inequality and Tight Euclidean Designs

Formalizes the Fisher-type lower bound on the cardinality of a Euclidean $t$-design on $p$
concentric spheres in $\mathbb{R}^n$ (Theorem 1.2 of Delsarte–Seidel, 1989) and the definition
of tight Euclidean designs, together with the explicit tightness counts $N(3, 2, 5) = 14$,
$N(3, 3, 7) = 26$, and $N(4, 2, 7) = 48$ from Sections 1 and 4 of Béla Bajnok, *Orbits of the
hyperoctahedral group as Euclidean designs*.

## Main declarations

* `Papers.«arxiv-2406.04023».homSpaceDim`:
  $d(s) = \dim \mathrm{Hom}_s(\mathbb{R}^n) = \binom{s + n - 1}{n - 1}$ for $s \ge 0$ and $0$ for
  $s < 0$.
* `Papers.«arxiv-2406.04023».delsarteLayerDim`, `Papers.«arxiv-2406.04023».delsarteBoundN`:
  $N_k = d(\lfloor t/2 \rfloor + 2 - 2k) + d(\lfloor (t - 1)/2 \rfloor + 2 - 2k)$ and
  $N(n, p, t) = \sum_{k=1}^p N_k$.
* `Papers.«arxiv-2406.04023».theorem_FB`:
  Delsarte–Seidel Fisher-type bound $|{\cal X}| \ge N(n, p, t)$.
* `Papers.«arxiv-2406.04023».IsTightEuclideanDesign`:
  tightness predicate $|{\cal X}| = N(n, p, t)$.
* `Papers.«arxiv-2406.04023».delsarteBoundN_3_2_5`,
  `Papers.«arxiv-2406.04023».delsarteBoundN_3_3_7`,
  `Papers.«arxiv-2406.04023».delsarteBoundN_4_2_7`.

## Source correspondence

* `main.tex`:
  * Section 1 (lines 351–364, `\label{FB}`, `\label{JJ}`): `homSpaceDim`, `delsarteLayerDim`,
    `delsarteBoundN`, `theorem_FB`, `IsTightEuclideanDesign`.
  * Section 4 (line 1023): `delsarteBoundN_3_2_5`, `delsarteBoundN_3_3_7`, `delsarteBoundN_4_2_7`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_04023

open Finset MvPolynomial MeasureTheory
open scoped BigOperators

/-! ### 1. Homogeneous Dimension $d(s)$ and Delsarte–Seidel Bound $N(n, p, t)$ -/

/-- Dimension $d(s) = \dim \mathrm{Hom}_s(\mathbb{R}^n) = \binom{s + n - 1}{n - 1}$ for
$s \ge 0$, extended by $0$ for $s < 0$. -/
def homSpaceDim (n : ℕ) (s : ℤ) : ℕ :=
  if 0 ≤ s then Nat.choose (s.toNat + n - 1) (n - 1) else 0

/-- Definitional unfolding of `homSpaceDim`. -/
theorem homSpaceDim_def (n : ℕ) (s : ℤ) :
    homSpaceDim n s = if 0 ≤ s then Nat.choose (s.toNat + n - 1) (n - 1) else 0 := rfl

/-- For negative degree $s < 0$, the homogeneous dimension $d(s)$ vanishes. -/
@[simp]
theorem homSpaceDim_neg {n : ℕ} {s : ℤ} (hs : s < 0) : homSpaceDim n s = 0 := by
  simp [homSpaceDim, not_le.mpr hs]

/-- For nonnegative integer degree $s \in \mathbb{N}$, $d(s) = \binom{s + n - 1}{n - 1}$. -/
@[simp]
theorem homSpaceDim_ofNat (n s : ℕ) :
    homSpaceDim n (s : ℤ) = Nat.choose (s + n - 1) (n - 1) := by
  simp [homSpaceDim]

/-- For $n \ge 1$ and $s \ge 0$, `homSpaceDim n s` equals
$\dim_{\mathbb{R}} \mathrm{Hom}_s(\mathbb{R}^n)$. -/
theorem homSpaceDim_eq_finrank {n s : ℕ} (_hn : 1 ≤ n) :
    homSpaceDim n (s : ℤ) = Module.finrank ℝ (homogeneousSubmodule (Fin n) ℝ s) := by
  rw [homSpaceDim_ofNat, TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
    Nat.multichoose_eq]
  have h1 : n + s - 1 = s + (n - 1) := by omega
  have h2 : s + n - 1 = s + (n - 1) := by omega
  rw [h1, h2, Nat.choose_symm_add]

/-- Layer contribution
$N_k = d(\lfloor t / 2 \rfloor + 2 - 2k) + d(\lfloor (t - 1) / 2 \rfloor + 2 - 2k)$
in the Delsarte–Seidel Fisher-type bound. -/
def delsarteLayerDim (n t k : ℕ) : ℕ :=
  homSpaceDim n ((t : ℤ) / 2 + 2 - 2 * (k : ℤ)) +
    homSpaceDim n (((t : ℤ) - 1) / 2 + 2 - 2 * (k : ℤ))

/-- Definitional unfolding of `delsarteLayerDim`. -/
theorem delsarteLayerDim_def (n t k : ℕ) :
    delsarteLayerDim n t k =
      homSpaceDim n ((t : ℤ) / 2 + 2 - 2 * (k : ℤ)) +
        homSpaceDim n (((t : ℤ) - 1) / 2 + 2 - 2 * (k : ℤ)) := rfl

/-- Delsarte–Seidel Fisher-type lower bound
$N(n, p, t) = \sum_{k=1}^p N_k$. -/
def delsarteBoundN (n p t : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 p, delsarteLayerDim n t k

/-- Definitional unfolding of `delsarteBoundN`. -/
theorem delsarteBoundN_def (n p t : ℕ) :
    delsarteBoundN n p t = ∑ k ∈ Finset.Icc 1 p, delsarteLayerDim n t k := rfl

/-- A Euclidean $t$-design $({\cal X}, w)$ on $p = |R|$ concentric spheres is **tight** if
$|{\cal X}| = N(n, p, t)$. -/
def IsTightEuclideanDesign {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℕ) : Prop :=
  IsEuclideanDesign X w t ∧ X.card = delsarteBoundN n (normSpectrum X).card t

/-- Explicit Delsarte–Seidel tightness count $N(3, 2, 5) = 14$. -/
theorem delsarteBoundN_3_2_5 : delsarteBoundN 3 2 5 = 14 := by decide

/-- Explicit Delsarte–Seidel tightness count $N(3, 3, 7) = 26$. -/
theorem delsarteBoundN_3_3_7 : delsarteBoundN 3 3 7 = 26 := by decide

/-- Explicit Delsarte–Seidel tightness count $N(4, 2, 7) = 48$. -/
theorem delsarteBoundN_4_2_7 : delsarteBoundN 4 2 7 = 48 := by decide

/-! ### 2. Proof of the Delsarte–Seidel Fisher-Type Inequality -/

private def activeDegs (m p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 p).biUnion fun k ↦
    if 2 * (k : ℤ) ≤ (m : ℤ) + 2 then {((m : ℤ) + 2 - 2 * (k : ℤ)).toNat} else ∅

private def expSet (n m p : ℕ) : Finset (Fin n →₀ ℕ) :=
  (activeDegs m p).biUnion fun s ↦ (Finset.univ : Finset (Fin n)).finsuppAntidiag s

private lemma card_expSet_eq_sum {n : ℕ} (hn : 1 ≤ n) (m p : ℕ) :
    (expSet n m p).card = ∑ k ∈ Finset.Icc 1 p, homSpaceDim n ((m : ℤ) + 2 - 2 * (k : ℤ)) := by
  classical
  have hdisj_s : (activeDegs m p : Set ℕ).PairwiseDisjoint
      (fun s ↦ (Finset.univ : Finset (Fin n)).finsuppAntidiag s) := by
    intro s₁ _ s₂ _ hne
    refine Finset.disjoint_left.mpr fun d hd1 hd2 ↦ hne ?_
    rw [Finset.mem_finsuppAntidiag] at hd1 hd2
    exact hd1.1.symm.trans hd2.1
  rw [expSet, Finset.card_biUnion hdisj_s]
  have hdisj_k : (Finset.Icc 1 p : Set ℕ).PairwiseDisjoint (fun k ↦
      if 2 * (k : ℤ) ≤ (m : ℤ) + 2 then
        {((m : ℤ) + 2 - 2 * (k : ℤ)).toNat}
      else (∅ : Finset ℕ)) := by
    intro k₁ _ k₂ _ hne
    simp only [Finset.disjoint_left]
    intro s hs1 hs2
    split_ifs at hs1 hs2 with h1 h2
    · simp only [Finset.mem_singleton] at hs1 hs2
      omega
    all_goals simp at hs1 hs2
  rw [activeDegs, Finset.sum_biUnion hdisj_k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [Finset.sum_singleton, Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ,
      Fintype.card_fin, Nat.multichoose_eq]
    have hnonneg : 0 ≤ (m : ℤ) + 2 - 2 * (k : ℤ) := by omega
    rw [homSpaceDim, ite_eq_left_iff.mpr fun h ↦ absurd hnonneg h]
    have h1 : n + ((m : ℤ) + 2 - 2 * (k : ℤ)).toNat - 1 =
        ((m : ℤ) + 2 - 2 * (k : ℤ)).toNat + (n - 1) := by omega
    have h2 : ((m : ℤ) + 2 - 2 * (k : ℤ)).toNat + n - 1 =
        ((m : ℤ) + 2 - 2 * (k : ℤ)).toNat + (n - 1) := by omega
    rw [h1, h2, Nat.choose_symm_add]
  · simp only [Finset.sum_empty]
    rw [homSpaceDim, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private lemma mem_expSet_deg_le_and_parity {n m p : ℕ} {d : Fin n →₀ ℕ}
    (hd : d ∈ expSet n m p) :
    (d.sum fun _ e ↦ e) ≤ m ∧ (d.sum fun _ e ↦ e) % 2 = m % 2 := by
  rw [expSet, Finset.mem_biUnion] at hd
  rcases hd with ⟨s, hs, hd_s⟩
  rw [Finset.mem_finsuppAntidiag] at hd_s
  rw [activeDegs, Finset.mem_biUnion] at hs
  rcases hs with ⟨k, hk, hs_k⟩
  rw [Finset.mem_Icc] at hk
  split_ifs at hs_k with hle
  · rw [Finset.mem_singleton] at hs_k
    rw [Finsupp.sum_fintype d _ (fun _ ↦ rfl), hd_s.1, hs_k]
    have hnonneg : 0 ≤ (m : ℤ) + 2 - 2 * (k : ℤ) := by omega
    omega
  · simp at hs_k

private lemma totalDegree_finset_sum_le {σ R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) (B : ℕ)
    (hB : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans
      (max_le (hB a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)))

private lemma continuous_sq_eq_zero_of_integral_eq_zero {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (hsupp : μ.support = Set.univ) {f : α → ℝ} (hf : Continuous f)
    (hint : ∫ u, f u ^ 2 ∂μ = 0) (u₀ : α) : f u₀ = 0 := by
  have hsq_cont : Continuous (fun u ↦ f u ^ 2) := hf.pow 2
  have hsq_int : Integrable (fun u ↦ f u ^ 2) μ :=
    hsq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae : (fun u ↦ f u ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hsq_int).mp hint
  by_contra hne
  have hpos : 0 < f u₀ ^ 2 := sq_pos_of_ne_zero hne
  have hmem : u₀ ∈ μ.support := by rw [hsupp]; exact Set.mem_univ _
  have hmeas_pos : 0 < μ {u | 0 < f u ^ 2} :=
    (Measure.mem_support_iff_forall u₀).mp hmem {u | 0 < f u ^ 2}
      ((isOpen_lt continuous_const hsq_cont).mem_nhds hpos)
  have hmeas_zero : μ {u | 0 < f u ^ 2} = 0 :=
    measure_mono_null (fun _ (hu : 0 < f _ ^ 2) ↦ hu.ne') hae
  exact hmeas_pos.ne' hmeas_zero

private lemma normSpectrum_eq_image {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n))) :
    normSpectrum X = X.image (fun x ↦ ‖x‖) := rfl

private lemma layer_eq_filter {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    layer X r = X.filter (fun x ↦ ‖x‖ = r) := rfl

private lemma weightDist_eq_sum {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) :
    weightDist X w r = ∑ x ∈ layer X r, w x := rfl

private lemma evalVec_eq_zero_on_layers_of_sq_sum_eq_zero {n t : ℕ} (hn : 1 ≤ n)
    {X : Finset (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ∀ x ∈ X, 0 < w x) (hdes : IsEuclideanDesign X w t)
    {g : MvPolynomial (Fin n) ℝ} (hdeg : g.totalDegree ≤ t / 2)
    (hX : ∀ x ∈ X, evalVec g x = 0) :
    ∀ r ∈ normSpectrum X, ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      evalVec g (r • y) = 0 := by
  have hdeg2 : (g * g).totalDegree ≤ t :=
    (totalDegree_mul g g).trans (by omega)
  have hsum_eq : ∑ r ∈ normSpectrum X, weightDist X w r * sphereAverage r (g * g) =
      ∑ x ∈ X, w x * evalVec (g * g) x := hdes.2.2 (g * g) hdeg2
  have hrhs : ∑ x ∈ X, w x * evalVec (g * g) x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp [hX x hx]
  rw [hrhs] at hsum_eq
  have hnonneg : ∀ r ∈ normSpectrum X, 0 ≤ weightDist X w r * sphereAverage r (g * g) := by
    intro r hr
    have hW : 0 ≤ weightDist X w r := by
      rw [weightDist_eq_sum, layer_eq_filter]
      exact Finset.sum_nonneg fun x hx ↦ (hw x (Finset.mem_filter.mp hx).1).le
    have havg : 0 ≤ sphereAverage r (g * g) := by
      rw [sphereAverage_def]
      refine integral_nonneg fun y ↦ ?_
      simp [mul_self_nonneg]
    exact mul_nonneg hW havg
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq
  intro r hr y hy
  have hWpos : 0 < weightDist X w r := by
    rw [normSpectrum_eq_image, Finset.mem_image] at hr
    rcases hr with ⟨x₀, hx₀, rfl⟩
    rw [weightDist_eq_sum, layer_eq_filter]
    refine Finset.sum_pos (fun x hx ↦ hw x (Finset.mem_filter.mp hx).1) ⟨x₀, ?_⟩
    exact Finset.mem_filter.mpr ⟨hx₀, rfl⟩
  have havg0 : sphereAverage r (g * g) = 0 :=
    (mul_eq_zero.mp (hall0 r hr)).resolve_left hWpos.ne'
  rw [sphereAverage_def] at havg0
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hcs : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
  have heval_cont : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      evalVec g (r • u.1)) := by
    let proj : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
    have h1 : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        proj (r • u.1)) :=
      (EuclideanSpace.equiv (Fin n) ℝ).continuous.comp
        ((continuous_const (y := r)).smul continuous_subtype_val)
    exact (MvPolynomial.continuous_eval g).comp h1
  have hint_eq : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (evalVec g (r • u.1)) ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = 0 := by
    have hfun : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (evalVec g (r • u.1)) ^ 2) =
        fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          MvPolynomial.eval (fun i ↦ r * u.1 i) (g * g) := by
      ext u
      simp [evalVec_def, sq]
    rw [hfun]
    exact havg0
  exact @continuous_sq_eq_zero_of_integral_eq_zero _ _ hcs _ _
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    TauCeti.Probability.isFiniteMeasure_uniformSphereMeasure
    TauCeti.Probability.support_uniformSphereMeasure _ heval_cont hint_eq ⟨y, hy⟩

private lemma span_expSet_eq_zero_of_sphere_eq_zero {n m p : ℕ} (hn : 1 ≤ n)
    {R : Finset ℝ} (hRpos : ∀ r ∈ R, 0 < r) (hRcard : R.card = p)
    {c : (Fin n →₀ ℕ) → ℝ}
    (hsphere : ∀ r ∈ R, ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      evalVec (∑ d ∈ expSet n m p, c d • monomial d (1 : ℝ)) (r • y) = 0) :
    ∀ d ∈ expSet n m p, c d = 0 := by
  classical
  let f : MvPolynomial (Fin n) ℝ := ∑ d ∈ expSet n m p, c d • monomial d (1 : ℝ)
  have hf_eq : ∀ d : Fin n →₀ ℕ, f.coeff d = if d ∈ expSet n m p then c d else 0 := by
    intro d
    dsimp only [f]
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ x ∈ expSet n m p,
        (c x • (monomial x) (1 : ℝ)).coeff d = if x = d then c d else 0 := by
      intro x _
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
      split_ifs with h
      · subst h; simp
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  let K : Finset ℕ := (Finset.Icc 1 p).filter fun k ↦ 2 * (k : ℤ) ≤ (m : ℤ) + 2
  let degOf : ℕ → ℕ := fun k ↦ ((m : ℤ) + 2 - 2 * (k : ℤ)).toNat
  let comp : ℕ → MvPolynomial (Fin n) ℝ := fun k ↦
    ∑ d ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag (degOf k), c d • monomial d (1 : ℝ)
  have hcomp_hom : ∀ k ∈ K, (comp k).IsHomogeneous (degOf k) := by
    intro k _
    refine IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
    rw [Finset.mem_finsuppAntidiag] at hd
    have hdeg : d.degree = degOf k := by
      rw [Finsupp.degree_eq_sum]
      exact hd.1
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    exact isHomogeneous_monomial (c d) hdeg
  have hf_sum : f = ∑ k ∈ K, comp k := by
    have hinj : Set.InjOn degOf (K : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      simp only [K, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hk₁ hk₂
      dsimp only [degOf] at heq
      omega
    have hact : activeDegs m p = K.image degOf := by
      ext s
      simp only [activeDegs, K, degOf, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨k, hk, hs⟩
        split_ifs at hs with hle
        · rw [Finset.mem_singleton] at hs
          exact ⟨k, ⟨hk, hle⟩, hs.symm⟩
        · simp at hs
      · rintro ⟨k, ⟨hk, hle⟩, rfl⟩
        exact ⟨k, hk, by simp [hle]⟩
    have hdisj : (K : Set ℕ).PairwiseDisjoint
        (fun k ↦ (Finset.univ : Finset (Fin n)).finsuppAntidiag (degOf k)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      refine Finset.disjoint_left.mpr fun d hd1 hd2 ↦ hne (hinj hk₁ hk₂ ?_)
      rw [Finset.mem_finsuppAntidiag] at hd1 hd2
      exact hd1.1.symm.trans hd2.1
    have hbi : (K.image degOf).biUnion
        (fun s ↦ (Finset.univ : Finset (Fin n)).finsuppAntidiag s) =
        K.biUnion (fun k ↦ (Finset.univ : Finset (Fin n)).finsuppAntidiag (degOf k)) := by
      ext d
      simp [eq_comm]
    dsimp only [f, expSet, comp]
    rw [hact, hbi, Finset.sum_biUnion hdisj]
  have hcomp_sphere : ∀ k ∈ K, ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      evalVec (comp k) y = 0 := by
    intro k hk y hy
    let P : Polynomial ℝ := ∑ j ∈ K, Polynomial.monomial (p - j) (evalVec (comp j) y)
    have hP_deg : P.natDegree < p := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨?_, fun j hj ↦ ?_⟩
      · simp only [K, Finset.mem_filter, Finset.mem_Icc] at hk
        omega
      · simp only [K, Finset.mem_filter, Finset.mem_Icc] at hj
        exact (Polynomial.natDegree_monomial_le _).trans_lt (by omega)
    have hP_roots : ∀ r ∈ R, P.eval (r ^ 2) = 0 := by
      intro r hr
      have hrpos : 0 < r := hRpos r hr
      have h0 : evalVec f (r • y) = 0 := hsphere r hr y hy
      rw [hf_sum, evalVec_def, map_sum] at h0
      have hsum_ry : ∑ j ∈ K, evalVec (comp j) (r • y) = 0 := by
        simpa only [evalVec_def] using h0
      have hmul : r ^ (2 * p) * ∑ j ∈ K, evalVec (comp j) (r • y) = 0 := by
        rw [hsum_ry, mul_zero]
      rw [Finset.mul_sum] at hmul
      have hterm : ∀ j ∈ K,
          r ^ (2 * p) * evalVec (comp j) (r • y) =
            r ^ (m + 2) * (evalVec (comp j) y * (r ^ 2) ^ (p - j)) := by
        intro j hj
        have hhom := hcomp_hom j hj
        have heval_smul : evalVec (comp j) (r • y) = r ^ (degOf j) * evalVec (comp j) y := by
          simp only [evalVec_def]
          have hvec : (fun i ↦ (r • y) i) = r • (fun i ↦ y i) := rfl
          rw [hvec, hhom.eval_smul]
        rw [heval_smul]
        simp only [K, Finset.mem_filter, Finset.mem_Icc] at hj
        have hexp : 2 * p + degOf j = m + 2 + 2 * (p - j) := by
          dsimp only [degOf]
          omega
        calc r ^ (2 * p) * (r ^ degOf j * evalVec (comp j) y)
            = r ^ (2 * p + degOf j) * evalVec (comp j) y := by rw [pow_add]; ring
          _ = r ^ (m + 2 + 2 * (p - j)) * evalVec (comp j) y := by rw [hexp]
          _ = r ^ (m + 2) * (evalVec (comp j) y * (r ^ 2) ^ (p - j)) := by
              rw [pow_add, pow_mul]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hmul
      have hsum0 : ∑ j ∈ K, evalVec (comp j) y * (r ^ 2) ^ (p - j) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hrpos.ne')
      dsimp only [P]
      have heval_sum : ∀ s : Finset ℕ,
          (∑ j ∈ s, Polynomial.monomial (p - j) (evalVec (comp j) y)).eval (r ^ 2) =
            ∑ j ∈ s, evalVec (comp j) y * (r ^ 2) ^ (p - j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih,
            Polynomial.eval_monomial, mul_comm]
      rw [heval_sum, hsum0]
    have hRsq_card : (R.image (fun r : ℝ ↦ r ^ 2)).card = p := by
      rw [Finset.card_image_of_injOn, hRcard]
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : 0 < r₁ := hRpos r₁ hr₁
      have h2 : 0 < r₂ := hRpos r₂ hr₂
      nlinarith
    have hP0 : P = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (R.image (fun r ↦ r ^ 2))
        ?_ (hRsq_card.symm ▸ hP_deg)
      intro z hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨r, hr, rfl⟩
      exact hP_roots r hr
    have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff (p - k)) hP0
    dsimp only [P] at hcoeff
    have hcoeff_sum : ∀ s : Finset ℕ,
        (∑ j ∈ s, Polynomial.monomial (p - j) (evalVec (comp j) y)).coeff (p - k) =
          ∑ j ∈ s, (Polynomial.monomial (p - j) (evalVec (comp j) y)).coeff (p - k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    rw [hcoeff_sum, Polynomial.coeff_zero] at hcoeff
    have hinj_sub : ∀ j ∈ K, p - j = p - k ↔ j = k := by
      intro j hj
      simp only [K, Finset.mem_filter, Finset.mem_Icc] at hj hk
      omega
    rw [Finset.sum_eq_single k] at hcoeff
    · simpa using hcoeff
    · intro j hj hne
      have hne_sub : p - j ≠ p - k := fun h ↦ hne ((hinj_sub j hj).mp h)
      simp [Polynomial.coeff_monomial, hne_sub]
    · intro hnot; exact False.elim (hnot hk)
  have hcomp_zero : ∀ k ∈ K, comp k = 0 := by
    intro k hk
    have hall_vec : ∀ x : EuclideanSpace ℝ (Fin n), evalVec (comp k) x = 0 := by
      intro x
      by_cases hx : x = 0
      · subst hx
        by_cases hdeg0 : degOf k = 0
        · have hp_pos : 1 ≤ p := by
            simp only [K, Finset.mem_filter, Finset.mem_Icc] at hk; omega
          have hRne : R.Nonempty := Finset.card_pos.mp (hRcard.symm ▸ hp_pos)
          rcases hRne with ⟨r, hr⟩
          have hrpos : 0 < r := hRpos r hr
          have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
          let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
          have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
            simp [u]
          have h0 := hcomp_sphere k hk u hu
          have hhom := hcomp_hom k hk
          rw [hdeg0] at hhom
          rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
            MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hhom
          rw [hhom, evalVec_C] at h0 ⊢
          exact h0
        · have hhom := hcomp_hom k hk
          simp only [evalVec_def]
          have h0vec : (fun i : Fin n ↦ (0 : EuclideanSpace ℝ (Fin n)) i) = 0 := rfl
          rw [h0vec, MvPolynomial.eval_zero]
          exact hhom.constantCoeff_eq_zero hdeg0
      · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
        have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [Metric.mem_sphere, dist_zero_right]
          dsimp only [u]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
            inv_mul_cancel₀ hnorm_pos.ne']
        have hhom := hcomp_hom k hk
        have hx_eq : x = ‖x‖ • u := by
          simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
        rw [hx_eq, evalVec_def]
        have hvec : (fun i ↦ (‖x‖ • u) i) = ‖x‖ • (fun i ↦ u i) := rfl
        rw [hvec, hhom.eval_smul]
        have h0 := hcomp_sphere k hk u hu
        rw [evalVec_def] at h0
        simp [h0]
    exact MvPolynomial.funext fun v ↦ hall_vec (WithLp.toLp 2 v)
  have hf0 : f = 0 := by
    rw [hf_sum]
    exact Finset.sum_eq_zero hcomp_zero
  intro d hd
  have h1 := hf_eq d
  rw [hf0, AddMonoidAlgebra.coeff_zero, ite_eq_left_iff.mpr fun h ↦ absurd hd h] at h1
  exact h1.symm

private lemma exists_antipodal_half {n : ℕ} {X : Finset (EuclideanSpace ℝ (Fin n))}
    (hX0 : ∀ x ∈ X, x ≠ 0) (hant : ∀ x ∈ X, -x ∈ X) :
    ∃ Xpos : Finset (EuclideanSpace ℝ (Fin n)),
      Xpos ⊆ X ∧ 2 * Xpos.card = X.card ∧ ∀ x ∈ X, x ∈ Xpos ∨ -x ∈ Xpos := by
  classical
  induction X using Finset.strongInduction with
  | H X ih =>
    rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
    · have hx₀_neg : -x₀ ∈ X := hant x₀ hx₀
      have hne : -x₀ ≠ x₀ := by
        intro heq
        have h2 : (2 : ℝ) • x₀ = 0 := by
          rw [two_smul]
          calc x₀ + x₀ = (-x₀) + x₀ := by rw [heq]
            _ = 0 := neg_add_cancel x₀
        have : x₀ = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
        exact hX0 x₀ hx₀ this
      let X' := (X.erase x₀).erase (-x₀)
      have hsub' : X' ⊂ X := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        · intro heq
          have : x₀ ∈ X' := heq ▸ hx₀
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1 rfl
      have hX'0 : ∀ x ∈ X', x ≠ 0 := fun x hx ↦ hX0 x (hsub'.subset hx)
      have hant' : ∀ x ∈ X', -x ∈ X' := by
        intro x hx
        simp only [X', Finset.mem_erase] at hx ⊢
        refine ⟨?_, ?_, hant x hx.2.2⟩
        · intro h1; exact hx.2.1 (neg_injective h1)
        · intro h2; exact hx.1 (neg_injective (h2.trans (neg_neg x₀).symm))
      obtain ⟨X'pos, hsub_pos, hcard_pos, hcov_pos⟩ := ih X' hsub' hX'0 hant'
      refine ⟨insert x₀ X'pos, ?_, ?_, ?_⟩
      · exact Finset.insert_subset hx₀ (hsub_pos.trans hsub'.subset)
      · have hx₀_not : x₀ ∉ X'pos := fun h ↦ by
          have := hsub_pos h
          simp only [X', Finset.mem_erase] at this
          exact this.2.1 rfl
        have hcard_X' : X'.card + 2 = X.card := by
          have h1 : (X.erase x₀).card + 1 = X.card := Finset.card_erase_add_one hx₀
          have hmem_neg : -x₀ ∈ X.erase x₀ := Finset.mem_erase.mpr ⟨hne, hx₀_neg⟩
          have h2 : X'.card + 1 = (X.erase x₀).card := Finset.card_erase_add_one hmem_neg
          omega
        rw [Finset.card_insert_of_notMem hx₀_not]
        omega
      · intro x hx
        by_cases h1 : x = x₀
        · exact Or.inl (by simp [h1])
        · by_cases h2 : x = -x₀
          · exact Or.inr (by simp [h2])
          · have hx' : x ∈ X' := by
              simp only [X', Finset.mem_erase]
              exact ⟨h2, h1, hx⟩
            rcases hcov_pos x hx' with hl | hr
            · exact Or.inl (Finset.mem_insert_of_mem hl)
            · exact Or.inr (Finset.mem_insert_of_mem hr)

/-- Delsarte–Seidel Fisher-type inequality (1989):
Suppose $({\cal X}, w)$ is a Euclidean $t$-design in $\mathbb{R}^n$ ($n \ge 1$,
${\cal X} \subset \mathbb{R}^n \setminus \{{\bf 0}\}$, $w > 0$) on $p = |R|$ layers; if $t$ is
odd, assume further that $({\cal X}, w)$ is antipodal. Then $|{\cal X}| \ge N(n, p, t)$. -/
theorem theorem_FB {n t : ℕ} (hn : 1 ≤ n)
    {X : Finset (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hX0 : ∀ x ∈ X, x ≠ 0) (hw : ∀ x ∈ X, 0 < w x)
    (hdes : IsEuclideanDesign X w t) (hant : Odd t → IsAntipodal X w) :
    delsarteBoundN n (normSpectrum X).card t ≤ X.card := by
  classical
  set p := (normSpectrum X).card
  have hRpos : ∀ r ∈ normSpectrum X, 0 < r := by
    intro r hr
    rw [normSpectrum_eq_image, Finset.mem_image] at hr
    rcases hr with ⟨x, hx, rfl⟩
    exact norm_pos_iff.mpr (hX0 x hx)
  rcases Nat.even_or_odd t with heven | hodd
  · rcases eq_or_ne t 0 with rfl | ht0
    · simp only [delsarteBoundN, delsarteLayerDim]
      rcases Nat.eq_zero_or_pos p with hp0 | hppos
      · simp [hp0]
      · have hXne : X.Nonempty := by
          have hRne : (normSpectrum X).Nonempty := Finset.card_pos.mp hppos
          rcases hRne with ⟨r, hr⟩
          rw [normSpectrum_eq_image, Finset.mem_image] at hr
          rcases hr with ⟨x, hx, _⟩
          exact ⟨x, hx⟩
        have hsum : ∑ k ∈ Finset.Icc 1 p,
            (homSpaceDim n (((0 : ℕ) : ℤ) / 2 + 2 - 2 * (k : ℤ)) +
              homSpaceDim n ((((0 : ℕ) : ℤ) - 1) / 2 + 2 - 2 * (k : ℤ))) = 1 := by
          rw [Finset.sum_eq_single 1]
          · simp [homSpaceDim, Nat.choose_self]
          · intro k hk hne
            rw [Finset.mem_Icc] at hk
            have h1 : ((0 : ℕ) : ℤ) / 2 + 2 - 2 * (k : ℤ) < 0 := by norm_num; omega
            have h2 : (((0 : ℕ) : ℤ) - 1) / 2 + 2 - 2 * (k : ℤ) < 0 := by norm_num; omega
            rw [homSpaceDim_neg h1, homSpaceDim_neg h2, add_zero]
          · intro hnot
            exact False.elim (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hppos⟩))
        rw [hsum]
        exact Finset.card_pos.mpr hXne
    · obtain ⟨e, ht_eq⟩ : ∃ e, t = 2 * (e + 1) := by
        rcases heven with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      subst ht_eq
      have hdiv0 : ((2 * (e + 1) : ℕ) : ℤ) / 2 = (e + 1 : ℕ) := by omega
      have hdiv1 : (((2 * (e + 1) : ℕ) : ℤ) - 1) / 2 = (e : ℕ) := by omega
      have hbound_eq : delsarteBoundN n p (2 * (e + 1)) =
          (expSet n (e + 1) p).card + (expSet n e p).card := by
        rw [delsarteBoundN, card_expSet_eq_sum hn, card_expSet_eq_sum hn,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [delsarteLayerDim, hdiv0, hdiv1]
      rw [hbound_eq]
      let ι := {d : Fin n →₀ ℕ // d ∈ expSet n (e + 1) p} ⊕
        {d : Fin n →₀ ℕ // d ∈ expSet n e p}
      let v : ι → (X → ℝ) := fun idx x ↦ match idx with
        | .inl d => evalVec (monomial d.1 (1 : ℝ)) x.1
        | .inr d => evalVec (monomial d.1 (1 : ℝ)) x.1
      have hv_li : LinearIndependent ℝ v := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        let f : MvPolynomial (Fin n) ℝ :=
          ∑ d ∈ expSet n (e + 1) p,
            (if hd : d ∈ expSet n (e + 1) p then c (.inl ⟨d, hd⟩) else 0) •
              monomial d (1 : ℝ)
        let g : MvPolynomial (Fin n) ℝ :=
          ∑ d ∈ expSet n e p,
            (if hd : d ∈ expSet n e p then c (.inr ⟨d, hd⟩) else 0) •
              monomial d (1 : ℝ)
        have hfg_X : ∀ x ∈ X, evalVec (f + g) x = 0 := by
          intro x hx
          have hcx := congrFun hc ⟨x, hx⟩
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, v] at hcx
          rw [Fintype.sum_sum_type] at hcx
          have hf_x : evalVec f x = ∑ d : {d // d ∈ expSet n (e + 1) p},
              c (.inl d) * evalVec (monomial d.1 (1 : ℝ)) x := by
            simp only [f, evalVec_def, map_sum]
            rw [← Finset.sum_coe_sort (expSet n (e + 1) p)]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            simp [d.2]
          have hg_x : evalVec g x = ∑ d : {d // d ∈ expSet n e p},
              c (.inr d) * evalVec (monomial d.1 (1 : ℝ)) x := by
            simp only [g, evalVec_def, map_sum]
            rw [← Finset.sum_coe_sort (expSet n e p)]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            simp [d.2]
          rw [evalVec_def, map_add, ← evalVec_def, ← evalVec_def, hf_x, hg_x]
          exact hcx
        have hfg_deg : (f + g).totalDegree ≤ (2 * (e + 1)) / 2 := by
          refine (totalDegree_add f g).trans (max_le ?_ ?_)
          · refine totalDegree_finset_sum_le _ _ _ fun d hd ↦ ?_
            have hle := (mem_expSet_deg_le_and_parity hd).1
            have hmon : (monomial d (1 : ℝ)).totalDegree ≤ d.sum fun _ e ↦ e :=
              totalDegree_monomial_le d (1 : ℝ)
            exact (totalDegree_smul_le _ _).trans (hmon.trans (by omega))
          · refine totalDegree_finset_sum_le _ _ _ fun d hd ↦ ?_
            have hle := (mem_expSet_deg_le_and_parity hd).1
            have hmon : (monomial d (1 : ℝ)).totalDegree ≤ d.sum fun _ e ↦ e :=
              totalDegree_monomial_le d (1 : ℝ)
            exact (totalDegree_smul_le _ _).trans (hmon.trans (by omega))
        have hfg_sph := evalVec_eq_zero_on_layers_of_sq_sum_eq_zero hn hw hdes hfg_deg hfg_X
        have hf_par : ∀ r ∈ normSpectrum X, ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            evalVec f (r • (-y)) = (-1 : ℝ) ^ (e + 1) * evalVec f (r • y) := by
          intro r _ y _
          dsimp only [f]
          rw [evalVec_def, map_sum, evalVec_def, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hpar := (mem_expSet_deg_le_and_parity hd).2
          have hdeg_d : d.degree = d.sum fun _ a ↦ a := by
            rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype d _ (fun _ ↦ rfl)]
          have hhom : (monomial d (1 : ℝ)).IsHomogeneous (d.sum fun _ a ↦ a) :=
            isHomogeneous_monomial (1 : ℝ) hdeg_d
          simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
          have hneg_vec : (fun i ↦ (r • (-y)) i) = (-1 : ℝ) • (fun i ↦ (r • y) i) := by
            ext i; simp
          rw [hneg_vec, hhom.eval_smul]
          have hpow : (-1 : ℝ) ^ (d.sum fun _ a ↦ a) = (-1 : ℝ) ^ (e + 1) := by
            rw [neg_one_pow_eq_pow_mod_two, hpar, ← neg_one_pow_eq_pow_mod_two]
          rw [hpow]
          ring
        have hg_par : ∀ r ∈ normSpectrum X, ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            evalVec g (r • (-y)) = (-1 : ℝ) ^ e * evalVec g (r • y) := by
          intro r _ y _
          dsimp only [g]
          rw [evalVec_def, map_sum, evalVec_def, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hpar := (mem_expSet_deg_le_and_parity hd).2
          have hdeg_d : d.degree = d.sum fun _ a ↦ a := by
            rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype d _ (fun _ ↦ rfl)]
          have hhom : (monomial d (1 : ℝ)).IsHomogeneous (d.sum fun _ a ↦ a) :=
            isHomogeneous_monomial (1 : ℝ) hdeg_d
          simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
          have hneg_vec : (fun i ↦ (r • (-y)) i) = (-1 : ℝ) • (fun i ↦ (r • y) i) := by
            ext i; simp
          rw [hneg_vec, hhom.eval_smul]
          have hpow : (-1 : ℝ) ^ (d.sum fun _ a ↦ a) = (-1 : ℝ) ^ e := by
            rw [neg_one_pow_eq_pow_mod_two, hpar, ← neg_one_pow_eq_pow_mod_two]
          rw [hpow]
          ring
        have hf_sph : ∀ r ∈ normSpectrum X, ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            evalVec f (r • y) = 0 := by
          intro r hr y hy
          have hny : -y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
            simpa using hy
          have h1 := hfg_sph r hr y hy
          have h2 := hfg_sph r hr (-y) hny
          rw [evalVec_def, map_add, ← evalVec_def, ← evalVec_def] at h1 h2
          rw [hf_par r hr y hy, hg_par r hr y hy] at h2
          have hdiff : ((-1 : ℝ) ^ (e + 1) - (-1 : ℝ) ^ e) * evalVec f (r • y) = 0 := by
            linear_combination h2 - (-1 : ℝ) ^ e * h1
          have hsign : (-1 : ℝ) ^ (e + 1) - (-1 : ℝ) ^ e ≠ 0 := by
            rcases neg_one_pow_eq_or ℝ e with h | h <;> simp [pow_succ, h]; norm_num
          exact (mul_eq_zero.mp hdiff).resolve_left hsign
        have hg_sph : ∀ r ∈ normSpectrum X, ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            evalVec g (r • y) = 0 := by
          intro r hr y hy
          have h1 := hfg_sph r hr y hy
          rw [evalVec_def, map_add, ← evalVec_def, ← evalVec_def, hf_sph r hr y hy, zero_add]
            at h1
          exact h1
        have hf_coeff0 := span_expSet_eq_zero_of_sphere_eq_zero hn hRpos rfl hf_sph
        have hg_coeff0 := span_expSet_eq_zero_of_sphere_eq_zero hn hRpos rfl hg_sph
        rintro (⟨d, hd⟩ | ⟨d, hd⟩)
        · simpa [hd] using hf_coeff0 d hd
        · simpa [hd] using hg_coeff0 d hd
      have hcard : Fintype.card ι ≤ Module.finrank ℝ (X → ℝ) := hv_li.fintype_card_le_finrank
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Module.finrank_pi] at hcard
      simpa using hcard
  · obtain ⟨e, ht_eq⟩ := hodd
    subst ht_eq
    have hdiv0 : ((2 * e + 1 : ℕ) : ℤ) / 2 = (e : ℕ) := by omega
    have hdiv1 : (((2 * e + 1 : ℕ) : ℤ) - 1) / 2 = (e : ℕ) := by omega
    have hbound_eq : delsarteBoundN n p (2 * e + 1) = 2 * (expSet n e p).card := by
      rw [delsarteBoundN, card_expSet_eq_sum hn, two_mul (∑ _ ∈ _, _), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [delsarteLayerDim, hdiv0, hdiv1]
    rw [hbound_eq]
    have hant' := hant ⟨e, rfl⟩
    obtain ⟨Xpos, hsub_pos, hcard_pos, hcov_pos⟩ :=
      exists_antipodal_half hX0 (fun x hx ↦ (hant' x hx).1)
    let v : {d : Fin n →₀ ℕ // d ∈ expSet n e p} → (Xpos → ℝ) :=
      fun d x ↦ evalVec (monomial d.1 (1 : ℝ)) x.1
    have hv_li : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let f : MvPolynomial (Fin n) ℝ :=
        ∑ d ∈ expSet n e p, (if hd : d ∈ expSet n e p then c ⟨d, hd⟩ else 0) •
          monomial d (1 : ℝ)
      have hf_Xpos : ∀ x ∈ Xpos, evalVec f x = 0 := by
        intro x hx
        have hcx := congrFun hc ⟨x, hx⟩
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, v] at hcx
        simp only [f, evalVec_def, map_sum]
        rw [← Finset.sum_coe_sort (expSet n e p)]
        refine (Finset.sum_congr rfl fun d _ ↦ ?_).trans hcx
        simp [evalVec_def, d.2]
      have hf_neg : ∀ x : EuclideanSpace ℝ (Fin n),
          evalVec f (-x) = (-1 : ℝ) ^ e * evalVec f x := by
        intro x
        dsimp only [f]
        rw [evalVec_def, map_sum, evalVec_def, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hpar := (mem_expSet_deg_le_and_parity hd).2
        have hdeg_d : d.degree = d.sum fun _ a ↦ a := by
          rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype d _ (fun _ ↦ rfl)]
        have hhom : (monomial d (1 : ℝ)).IsHomogeneous (d.sum fun _ a ↦ a) :=
          isHomogeneous_monomial (1 : ℝ) hdeg_d
        simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
        have hneg_vec : (fun i ↦ (-x) i) = (-1 : ℝ) • (fun i ↦ x i) := by ext i; simp
        rw [hneg_vec, hhom.eval_smul]
        have hpow : (-1 : ℝ) ^ (d.sum fun _ a ↦ a) = (-1 : ℝ) ^ e := by
          rw [neg_one_pow_eq_pow_mod_two, hpar, ← neg_one_pow_eq_pow_mod_two]
        rw [hpow]
        ring
      have hf_X : ∀ x ∈ X, evalVec f x = 0 := by
        intro x hx
        rcases hcov_pos x hx with h1 | h2
        · exact hf_Xpos x h1
        · have h0 := hf_Xpos (-x) h2
          rw [hf_neg x] at h0
          have hsign : (-1 : ℝ) ^ e ≠ 0 := pow_ne_zero _ (by norm_num)
          exact (mul_eq_zero.mp h0).resolve_left hsign
      have hf_deg : f.totalDegree ≤ (2 * e + 1) / 2 := by
        refine totalDegree_finset_sum_le _ _ _ fun d hd ↦ ?_
        have hle := (mem_expSet_deg_le_and_parity hd).1
        have hmon : (monomial d (1 : ℝ)).totalDegree ≤ d.sum fun _ e ↦ e :=
          totalDegree_monomial_le d (1 : ℝ)
        exact (totalDegree_smul_le _ _).trans (hmon.trans (by omega))
      have hf_sph := evalVec_eq_zero_on_layers_of_sq_sum_eq_zero hn hw hdes hf_deg hf_X
      have hf_coeff0 := span_expSet_eq_zero_of_sphere_eq_zero hn hRpos rfl hf_sph
      rintro ⟨d, hd⟩
      simpa [hd] using hf_coeff0 d hd
    have hcard : Fintype.card {d : Fin n →₀ ℕ // d ∈ expSet n e p} ≤
        Module.finrank ℝ (Xpos → ℝ) :=
      hv_li.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi] at hcard
    simp at hcard
    omega

end Papers.arxiv_2406_04023
