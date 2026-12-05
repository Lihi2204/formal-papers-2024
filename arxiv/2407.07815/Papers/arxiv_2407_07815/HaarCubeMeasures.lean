module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balazs Szegedy, "A higher-order
   generalization of group theory", arXiv:2407.07815, https://arxiv.org/abs/2407.07815v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2407_07815.AffineCubes
public import TauCeti.RepresentationTheory.Compact.RegularRepresentation

/-!
# Haar Probability Uniqueness and Random Cube Distributions

This module formalizes the uniqueness of left- and right-invariant Haar probability measure on
compact topological groups (Section 2) and the probabilistic theory of random simple and general
cube distributions $\nu_{G,k}$ and $\nu'_{G,k}$ (Section 4) of Balázs Szegedy,
*A higher-order generalization of group theory* (`arXiv:2407.07815v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2407_07815.eq_haarProb_of_isMulLeftInvariant_isProbabilityMeasure`,
  `eq_haarProb_of_isMulRightInvariant_isProbabilityMeasure`: uniqueness of normalized left- and
  right-invariant Borel probability measure on a compact topological group (`TauCeti.haarProb G`).
* `Papers.arxiv_2407_07815.simpleCubeParam`, `simpleCubeMeasure`,
  `generalCubeParam`, `generalCubeMeasure`: random simple cube distribution $\nu_{G,k}$ and
  random general cube distribution $\nu'_{G,k}$ on `Cube k → G`.
* `Papers.arxiv_2407_07815.iIndepFun_groupConj_snoc`: conjugation by an independent uniform
  element preserves joint independence and uniformity.
* `Papers.arxiv_2407_07815.simpleCubeMeasure_eq_generalCubeMeasure`: equality of the random
  simple and general cube measures $\nu_{G,k} = \nu'_{G,k}$ for `0 < k`.

## Source correspondence

* Section 2, Haar probability measure (line 230):
  `eq_haarProb_of_isMulLeftInvariant_isProbabilityMeasure`,
  `eq_haarProb_of_isMulRightInvariant_isProbabilityMeasure`.
* Section 4, random cube distributions $\nu_{G,k}$ and $\nu'_{G,k}$ (lines 293, 302):
  `simpleCubeParam`, `simpleCubeMeasure`, `generalCubeParam`, `generalCubeMeasure`.
* Section 4, Lemma 4.4 (`\label{conjindep}`, line 318): `iIndepFun_groupConj_snoc`.
* Section 4, Proposition 4.5 (`\label{samesure}`, line 324):
  `simpleCubeMeasure_eq_generalCubeMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2407_07815

/-! ### Section 2: Uniqueness of normalized Haar measure on compact groups -/

section HaarUniqueness

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Uniqueness of the left-invariant Borel probability measure on a compact topological group. -/
theorem eq_haarProb_of_isMulLeftInvariant_isProbabilityMeasure (μ : Measure G)
    [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] :
    μ = TauCeti.haarProb G :=
  Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ (TauCeti.haarProb G) (by simp)

/-- Uniqueness of the right-invariant Borel probability measure on a compact topological group. -/
theorem eq_haarProb_of_isMulRightInvariant_isProbabilityMeasure (μ : Measure G)
    [μ.IsMulRightInvariant] [IsProbabilityMeasure μ] :
    μ = TauCeti.haarProb G := by
  have hinv : μ.inv.IsMulLeftInvariant := inferInstance
  have hprob : IsProbabilityMeasure μ.inv :=
    ⟨by rw [Measure.inv_apply, Set.inv_univ, measure_univ]⟩
  have heq : μ.inv = TauCeti.haarProb G :=
    eq_haarProb_of_isMulLeftInvariant_isProbabilityMeasure μ.inv
  calc
    μ = μ.inv.inv := by simp
    _ = (TauCeti.haarProb G).inv := by rw [heq]
    _ = TauCeti.haarProb G := Measure.inv_eq_self (TauCeti.haarProb G)

end HaarUniqueness

/-! ### Section 4: Random cube distributions on compact groups -/

section RandomCubeMeasures

/-- Parametrization of a simple $k$-dimensional cube from a tuple $(a_0, a_1, \dots, a_k) \in
G^{k+1}$: $c(v) = a_0 \prod_{i=1}^k a_i^{v_i}$. -/
def simpleCubeParam (k : ℕ) {G : Type*} [Group G] (a : Fin (k + 1) → G) : Cube k → G :=
  simpleCubeEval (a 0) (fun i ↦ a i.succ)

theorem simpleCubeParam_def (k : ℕ) {G : Type*} [Group G] (a : Fin (k + 1) → G) :
    simpleCubeParam k a = simpleCubeEval (a 0) (fun i ↦ a i.succ) := rfl

@[simp, grind =]
theorem simpleCubeParam_apply (k : ℕ) {G : Type*} [Group G]
    (a : Fin (k + 1) → G) (v : Cube k) :
    simpleCubeParam k a v = a 0 * orderedProd (fun i : Fin k ↦ a i.succ ^ (v i : ℕ)) := rfl

/-- Measurability of the left-to-right ordered group product `(Fin n → G) → G`. -/
lemma measurable_orderedProd {n : ℕ} {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] :
    Measurable (orderedProd (n := n) (G := G)) := by
  induction n with
  | zero =>
    have hconst : (orderedProd (n := 0) (G := G)) = fun _ ↦ 1 := by
      funext g
      exact orderedProd_zero g
    rw [hconst]
    exact measurable_const
  | succ n ih =>
    have hsucc : (orderedProd (n := n + 1) (G := G)) =
        fun g ↦ g 0 * orderedProd (fun i : Fin n ↦ g i.succ) := by
      funext g
      exact orderedProd_succ g
    rw [hsucc]
    refine (measurable_pi_apply 0).mul (ih.comp ?_)
    exact measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ

/-- Measurability of the simple cube parametrization `simpleCubeParam k`. -/
lemma measurable_simpleCubeParam (k : ℕ) {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] :
    Measurable (simpleCubeParam k (G := G)) := by
  refine measurable_pi_iff.mpr fun v ↦ ?_
  have hmul : (fun a : Fin (k + 1) → G ↦ simpleCubeParam k a v) =
      fun a ↦ a 0 * orderedProd (fun i : Fin k ↦ a i.succ ^ (v i : ℕ)) := rfl
  rw [hmul]
  refine (measurable_pi_apply 0).mul ((measurable_orderedProd (n := k)).comp ?_)
  exact measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.succ).pow_const (v i : ℕ)

/-- Parametrization of a general $k$-dimensional cube from a system
$a : \mathrm{Fin}\,k \times \mathrm{Fin}\,2 \to G$:
$c(v) = \prod_{i=1}^k a_{i, v_i}$. -/
def generalCubeParam (k : ℕ) {G : Type*} [Group G] (a : Fin k × Fin 2 → G) : Cube k → G :=
  generalCubeEval (fun i j ↦ a (i, j))

theorem generalCubeParam_def (k : ℕ) {G : Type*} [Group G] (a : Fin k × Fin 2 → G) :
    generalCubeParam k a = generalCubeEval (fun i j ↦ a (i, j)) := rfl

@[simp, grind =]
theorem generalCubeParam_apply (k : ℕ) {G : Type*} [Group G]
    (a : Fin k × Fin 2 → G) (v : Cube k) :
    generalCubeParam k a v = orderedProd (fun i : Fin k ↦ a (i, v i)) := rfl

/-- Measurability of the general cube parametrization `generalCubeParam k`. -/
lemma measurable_generalCubeParam (k : ℕ) {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] :
    Measurable (generalCubeParam k (G := G)) := by
  refine measurable_pi_iff.mpr fun v ↦ ?_
  have hgen : (fun a : Fin k × Fin 2 → G ↦ generalCubeParam k a v) =
      fun a ↦ orderedProd (fun i : Fin k ↦ a (i, v i)) := rfl
  rw [hgen]
  refine (measurable_orderedProd (n := k)).comp ?_
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i, v i)

section CompactGroupMeasures

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The Haar distribution $\nu_{G,k}$ on simple $k$-dimensional cubes in a compact group $G$. -/
noncomputable def simpleCubeMeasure (k : ℕ) : Measure (Cube k → G) :=
  (Measure.pi fun _ : Fin (k + 1) ↦ TauCeti.haarProb G).map (simpleCubeParam k)

theorem simpleCubeMeasure_def (k : ℕ) :
    simpleCubeMeasure G k =
      (Measure.pi fun _ : Fin (k + 1) ↦ TauCeti.haarProb G).map (simpleCubeParam k) := rfl

/-- `simpleCubeMeasure G k` is a probability measure on `Cube k → G`. -/
instance instIsProbabilityMeasureSimpleCubeMeasure [MeasurableMul₂ G] (k : ℕ) :
    IsProbabilityMeasure (simpleCubeMeasure G k) :=
  ⟨by rw [simpleCubeMeasure_def, Measure.map_apply (measurable_simpleCubeParam k) .univ,
      Set.preimage_univ, measure_univ]⟩

/-- The Haar distribution $\nu'_{G,k}$ on general $k$-dimensional cubes in a compact group $G$. -/
noncomputable def generalCubeMeasure (k : ℕ) : Measure (Cube k → G) :=
  (Measure.pi fun _ : Fin k × Fin 2 ↦ TauCeti.haarProb G).map (generalCubeParam k)

theorem generalCubeMeasure_def (k : ℕ) :
    generalCubeMeasure G k =
      (Measure.pi fun _ : Fin k × Fin 2 ↦ TauCeti.haarProb G).map (generalCubeParam k) := rfl

/-- `generalCubeMeasure G k` is a probability measure on `Cube k → G`. -/
instance instIsProbabilityMeasureGeneralCubeMeasure [MeasurableMul₂ G] (k : ℕ) :
    IsProbabilityMeasure (generalCubeMeasure G k) :=
  ⟨by rw [generalCubeMeasure_def, Measure.map_apply (measurable_generalCubeParam k) .univ,
      Set.preimage_univ, measure_univ]⟩

variable {G}

private lemma measurePreserving_groupConj (b : G) :
    MeasurePreserving (fun g : G ↦ groupConj g b) (TauCeti.haarProb G) (TauCeti.haarProb G) := by
  have hcomp : (fun g : G ↦ groupConj g b) = (· * b) ∘ (b⁻¹ * ·) := by
    funext g
    simp [groupConj_def, mul_assoc]
  rw [hcomp]
  exact (measurePreserving_mul_right (TauCeti.haarProb G) b).comp
    (measurePreserving_mul_left (TauCeti.haarProb G) b⁻¹)

private lemma measurePreserving_pi_groupConj (n : ℕ) (b : G) :
    MeasurePreserving (fun (x : Fin n → G) i ↦ groupConj (x i) b)
      (Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G)
      (Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G) := by
  refine ⟨measurable_pi_iff.mpr fun i ↦ (measurePreserving_groupConj b).1.comp
    (measurable_pi_apply i), ?_⟩
  rw [Measure.pi_map_pi (fun _ ↦ (measurePreserving_groupConj b).1.aemeasurable)]
  congr 1
  ext1 i
  exact (measurePreserving_groupConj b).map_eq

private lemma measurePreserving_skew_groupConj (n : ℕ) [MeasurableMul₂ G] :
    MeasurePreserving (fun p : (Fin n → G) × G ↦ (fun i ↦ groupConj (p.1 i) p.2, p.2))
      ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G).prod (TauCeti.haarProb G))
      ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G).prod (TauCeti.haarProb G)) := by
  have hswap := MeasurePreserving.skew_product
    (μa := TauCeti.haarProb G) (μb := TauCeti.haarProb G)
    (μc := Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G)
    (μd := Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G)
    (f := id)
    (g := fun (b : G) (x : Fin n → G) i ↦ groupConj (x i) b)
    (MeasurePreserving.id (TauCeti.haarProb G)) ?_ ?_
  · have h1 := Measure.measurePreserving_swap
      (μ := Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G) (ν := TauCeti.haarProb G)
    have h2 := Measure.measurePreserving_swap
      (μ := TauCeti.haarProb G) (ν := Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G)
    exact h2.comp (hswap.comp h1)
  · refine measurable_pi_iff.mpr fun i ↦ ?_
    have hm : (fun x : G × (Fin n → G) ↦
        Function.uncurry (fun b (x : Fin n → G) i ↦ groupConj (x i) b) x i) =
        fun x ↦ (x.1)⁻¹ * (x.2 i) * x.1 := by
      funext x
      rfl
    rw [hm]
    exact ((measurable_fst.inv.mul
      ((measurable_pi_apply (X := fun _ : Fin n ↦ G) i).comp measurable_snd)).mul
      measurable_fst)
  · exact Filter.Eventually.of_forall fun b ↦ (measurePreserving_pi_groupConj n b).map_eq

/-- Conjugation invariance of joint independence and Haar uniformity: if
$a_1, \dots, a_n, b$ are independent and Haar-uniform random elements of $G$, then
$a_1^b, \dots, a_n^b, b$ are also independent and Haar-uniform in $G$. -/
theorem iIndepFun_groupConj_snoc {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [MeasurableMul₂ G]
    {a : Fin n → Ω → G} {b : Ω → G}
    (ha_meas : ∀ i, Measurable (a i)) (hb_meas : Measurable b)
    (hindep : iIndepFun (Fin.snoc a b : Fin (n + 1) → Ω → G) ℙ)
    (ha_unif : ∀ i, ℙ.map (a i) = TauCeti.haarProb G)
    (hb_unif : ℙ.map b = TauCeti.haarProb G) :
    iIndepFun (Fin.snoc (fun i ω ↦ groupConj (a i ω) (b ω)) b : Fin (n + 1) → Ω → G) ℙ ∧
      (∀ i, ℙ.map (fun ω ↦ groupConj (a i ω) (b ω)) = TauCeti.haarProb G) ∧
      ℙ.map b = TauCeti.haarProb G := by
  let e : (Fin (n + 1) → G) ≃ᵐ G × (Fin n → G) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ G) (Fin.last n)
  let e' : (Fin (n + 1) → G) ≃ᵐ (Fin n → G) × G := e.trans MeasurableEquiv.prodComm
  have he_mp : MeasurePreserving e'
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G)
      ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G).prod (TauCeti.haarProb G)) := by
    have h1 := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ TauCeti.haarProb G) (Fin.last n)
    have h2 : MeasurePreserving (MeasurableEquiv.prodComm :
        G × (Fin n → G) → (Fin n → G) × G)
        ((TauCeti.haarProb G).prod (Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G))
        ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G).prod (TauCeti.haarProb G)) :=
      Measure.measurePreserving_swap
    exact h2.comp h1
  let T : (Fin n → G) × G → (Fin n → G) × G := fun p ↦ (fun i ↦ groupConj (p.1 i) p.2, p.2)
  have hT_mp : MeasurePreserving T
      ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G).prod (TauCeti.haarProb G))
      ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G).prod (TauCeti.haarProb G)) :=
    measurePreserving_skew_groupConj n
  let Φ : (Fin (n + 1) → G) → (Fin (n + 1) → G) := e'.symm ∘ T ∘ e'
  have hΦ_mp : MeasurePreserving Φ
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G)
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G) :=
    (he_mp.symm e').comp (hT_mp.comp he_mp)
  let snocOrig : Fin (n + 1) → Ω → G := Fin.snoc (α := fun _ ↦ Ω → G) a b
  have hsnoc_meas : ∀ j : Fin (n + 1), Measurable (snocOrig j) := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [snocOrig] using hb_meas
    · simpa [snocOrig] using ha_meas i
  have hmap_snoc : ℙ.map (fun ω j ↦ snocOrig j ω) =
      Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G := by
    rw [hindep.map_fun_eq_pi_map (fun j ↦ (hsnoc_meas j).aemeasurable)]
    congr 1
    ext1 j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [snocOrig] using hb_unif
    · simpa [snocOrig] using ha_unif i
  let snocConj : Fin (n + 1) → Ω → G :=
    Fin.snoc (α := fun _ ↦ Ω → G) (fun i ω ↦ groupConj (a i ω) (b ω)) b
  have hΦ_eq : ∀ ω : Ω, Φ (fun j ↦ snocOrig j ω) = fun j ↦ snocConj j ω := by
    intro ω
    funext j
    have he_eq : e (fun k ↦ snocOrig k ω) = (b ω, fun i : Fin n ↦ a i ω) := by
      ext x
      · simp [e, snocOrig, MeasurableEquiv.piFinSuccAbove]
      · simp [e, snocOrig, MeasurableEquiv.piFinSuccAbove, Fin.init, Fin.snoc_castSucc]
    have he'_eq : e' (fun k ↦ snocOrig k ω) = (fun i : Fin n ↦ a i ω, b ω) := by
      change MeasurableEquiv.prodComm (e (fun k ↦ snocOrig k ω)) = _
      rw [he_eq]
      rfl
    have hT_eq : T (e' (fun k ↦ snocOrig k ω)) =
        (fun i : Fin n ↦ groupConj (a i ω) (b ω), b ω) := by
      rw [he'_eq]
    have hΦ_apply : Φ (fun k ↦ snocOrig k ω) =
        e.symm (b ω, fun i : Fin n ↦ groupConj (a i ω) (b ω)) := by
      change e.symm (MeasurableEquiv.prodComm.symm (T (e' (fun k ↦ snocOrig k ω)))) = _
      rw [hT_eq]
      rfl
    rw [hΦ_apply]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [e, snocConj, MeasurableEquiv.piFinSuccAbove]
    · simp [e, snocConj, MeasurableEquiv.piFinSuccAbove]
  have hconj_meas : ∀ j : Fin (n + 1), Measurable (snocConj j) := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [snocConj] using hb_meas
    · simp only [snocConj, Fin.snoc_castSucc, groupConj_def]
      exact (hb_meas.inv.mul (ha_meas i)).mul hb_meas
  have hmap_conj : ℙ.map (fun ω j ↦ snocConj j ω) =
      Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G := by
    have hfun : (fun ω j ↦ snocConj j ω) = Φ ∘ (fun ω j ↦ snocOrig j ω) :=
      funext fun ω ↦ (hΦ_eq ω).symm
    rw [hfun, ← Measure.map_map hΦ_mp.measurable (measurable_pi_iff.mpr hsnoc_meas),
      hmap_snoc, hΦ_mp.map_eq]
  have hmarg : ∀ i : Fin n, ℙ.map (fun ω ↦ groupConj (a i ω) (b ω)) = TauCeti.haarProb G := by
    intro i
    have heval := (measurePreserving_eval (fun _ : Fin (n + 1) ↦ TauCeti.haarProb G)
      i.castSucc).map_eq
    rw [← hmap_conj, Measure.map_map (measurable_pi_apply i.castSucc)
      (measurable_pi_iff.mpr hconj_meas)] at heval
    simpa [Function.comp_def, snocConj] using heval
  refine ⟨?_, hmarg, hb_unif⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hconj_meas j).aemeasurable), hmap_conj]
  congr 1
  ext1 j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simpa [snocConj] using hb_unif.symm
  · simpa [snocConj] using (hmarg i).symm

private lemma simpleCubeMeasure_one_eq_generalCubeMeasure_one [MeasurableMul₂ G] :
    simpleCubeMeasure G 1 = generalCubeMeasure G 1 := by
  let ψ : (Fin 2 → G) → (Fin 1 × Fin 2 → G) :=
    fun a p ↦ if p.2 = 0 then a 0 else a 0 * a 1
  have hψ_meas : Measurable ψ := by
    refine measurable_pi_iff.mpr fun p ↦ ?_
    by_cases hp : p.2 = 0
    · simp only [ψ, hp, ↓reduceIte]
      exact measurable_pi_apply 0
    · simp only [ψ, hp, ↓reduceIte]
      exact (measurable_pi_apply 0).mul (measurable_pi_apply 1)
  have hcomp : (simpleCubeParam 1 (G := G)) = (generalCubeParam 1 (G := G)) ∘ ψ := by
    funext a v
    simp only [Function.comp_apply, simpleCubeParam_apply, generalCubeParam_apply,
      orderedProd_one]
    have hv : v 0 = 0 ∨ v 0 = 1 := Fin.exists_fin_two.mp ⟨v 0, rfl⟩
    rcases hv with h0 | h1
    · simp [ψ, h0]
    · simp [ψ, h1]
  have hskew : MeasurePreserving (fun p : G × G ↦ (p.1, p.1 * p.2))
      ((TauCeti.haarProb G).prod (TauCeti.haarProb G))
      ((TauCeti.haarProb G).prod (TauCeti.haarProb G)) := by
    refine MeasurePreserving.skew_product (MeasurePreserving.id (TauCeti.haarProb G)) ?_ ?_
    · exact measurable_fst.mul measurable_snd
    · exact Filter.Eventually.of_forall fun x ↦
        (measurePreserving_mul_left (TauCeti.haarProb G) x).map_eq
  let e₁ : (Fin 2 → G) ≃ᵐ G × G := MeasurableEquiv.piFinTwo (fun _ ↦ G)
  let e_prod : Fin 2 ≃ Fin 1 × Fin 2 :=
    { toFun := fun j ↦ (0, j)
      invFun := fun p ↦ p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _) rfl }
  let e_congr : (Fin 2 → G) ≃ᵐ (Fin 1 × Fin 2 → G) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ G) e_prod
  let e₂ : (Fin 1 × Fin 2 → G) ≃ᵐ G × G := e_congr.symm.trans (MeasurableEquiv.piFinTwo (fun _ ↦ G))
  have he₁ : MeasurePreserving e₁ (Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G)
      ((TauCeti.haarProb G).prod (TauCeti.haarProb G)) :=
    measurePreserving_piFinTwo (fun _ ↦ TauCeti.haarProb G)
  have he₂ : MeasurePreserving e₂ (Measure.pi fun _ : Fin 1 × Fin 2 ↦ TauCeti.haarProb G)
      ((TauCeti.haarProb G).prod (TauCeti.haarProb G)) := by
    have h1 : MeasurePreserving e_congr
        (Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G)
        (Measure.pi fun _ : Fin 1 × Fin 2 ↦ TauCeti.haarProb G) :=
      measurePreserving_piCongrLeft (fun _ : Fin 1 × Fin 2 ↦ TauCeti.haarProb G) e_prod
    exact (measurePreserving_piFinTwo (fun _ ↦ TauCeti.haarProb G)).comp (h1.symm _)
  have hψ_eq : ψ = e₂.symm ∘ (fun p : G × G ↦ (p.1, p.1 * p.2)) ∘ e₁ := by
    funext a p
    rcases p with ⟨i, j⟩
    fin_cases i
    have hcongr_val : ∀ x : Fin 2 → G, ∀ k : Fin 2, e_congr x (0, k) = x k := fun x k ↦ by
      change (MeasurableEquiv.piCongrLeft (fun _ ↦ G) e_prod) x (e_prod k) = x k
      simp [MeasurableEquiv.piCongrLeft]
    have he₂_symm : ∀ z : G × G,
        e₂.symm z = e_congr ((MeasurableEquiv.piFinTwo (fun _ ↦ G)).symm z) :=
      fun _ ↦ rfl
    fin_cases j
    · simp only [ψ, Function.comp_apply]
      rw [he₂_symm]
      change (if (0 : Fin 2) = 0 then a 0 else a 0 * a 1) =
        e_congr ((MeasurableEquiv.piFinTwo (fun _ ↦ G)).symm ((e₁ a).1, (e₁ a).1 * (e₁ a).2))
          (0, (0 : Fin 2))
      rw [hcongr_val]
      simp [e₁, MeasurableEquiv.piFinTwo]
    · simp only [ψ, Function.comp_apply]
      rw [he₂_symm]
      change (if (1 : Fin 2) = 0 then a 0 else a 0 * a 1) =
        e_congr ((MeasurableEquiv.piFinTwo (fun _ ↦ G)).symm ((e₁ a).1, (e₁ a).1 * (e₁ a).2))
          (0, (1 : Fin 2))
      rw [hcongr_val]
      simp [e₁, MeasurableEquiv.piFinTwo]
  have hψ_mp : MeasurePreserving ψ (Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G)
      (Measure.pi fun _ : Fin 1 × Fin 2 ↦ TauCeti.haarProb G) := by
    rw [hψ_eq]
    exact (he₂.symm _).comp (hskew.comp he₁)
  rw [simpleCubeMeasure_def, hcomp, ← Measure.map_map (measurable_generalCubeParam 1) hψ_meas,
    hψ_mp.map_eq, generalCubeMeasure_def]

end CompactGroupMeasures

/-- Equality of the random simple cube distribution and the random general cube distribution
$\nu_{G,k} = \nu'_{G,k}$ for every compact group $G$ and positive dimension $k > 0$. -/
theorem simpleCubeMeasure_eq_generalCubeMeasure (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableMul₂ G] {k : ℕ} (hk : 0 < k) :
    simpleCubeMeasure G k = generalCubeMeasure G k := by
  induction k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k ih =>
    cases k with
    | zero => exact simpleCubeMeasure_one_eq_generalCubeMeasure_one
    | succ m =>
      have ih' : simpleCubeMeasure G (m + 1) = generalCubeMeasure G (m + 1) := ih (Nat.succ_pos m)
      -- Split `Fin (m + 2) × Fin 2 → G` into `(Fin (m + 1) × Fin 2 → G) × (Fin 2 → G)`
      let splitGen : (Fin (m + 2) × Fin 2 → G) → (Fin (m + 1) × Fin 2 → G) × (Fin 2 → G) :=
        fun a ↦ (fun p ↦ a (p.1.castSucc, p.2), fun j ↦ a (Fin.last (m + 1), j))
      let joinGen : (Fin (m + 1) × Fin 2 → G) × (Fin 2 → G) → (Fin (m + 2) × Fin 2 → G) :=
        fun p q ↦ Fin.lastCases (fun j ↦ p.2 j) (fun i j ↦ p.1 (i, j)) q.1 q.2
      have hsplit_meas : Measurable splitGen := by
        refine Measurable.prodMk ?_ ?_
        · exact measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (p.1.castSucc, p.2)
        · exact measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.last (m + 1), j)
      have hjoin_meas : Measurable joinGen := by
        refine measurable_pi_iff.mpr fun q ↦ ?_
        rcases q with ⟨i, j⟩
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp only [joinGen, Fin.lastCases_last]
          exact (measurable_pi_apply j).comp measurable_snd
        · simp only [joinGen, Fin.lastCases_castSucc]
          exact (measurable_pi_apply (i', j)).comp measurable_fst
      let genEquiv : (Fin (m + 2) × Fin 2 → G) ≃ᵐ (Fin (m + 1) × Fin 2 → G) × (Fin 2 → G) :=
        { toFun := splitGen
          invFun := joinGen
          left_inv := fun a ↦ by
            funext q
            rcases q with ⟨i, j⟩
            refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp [splitGen, joinGen]
          right_inv := fun p ↦ by
            ext q
            · simp [splitGen, joinGen]
            · simp [splitGen, joinGen]
          measurable_toFun := hsplit_meas
          measurable_invFun := hjoin_meas }
      have hgen_mp : MeasurePreserving genEquiv
          (Measure.pi fun _ : Fin (m + 2) × Fin 2 ↦ TauCeti.haarProb G)
          ((Measure.pi fun _ : Fin (m + 1) × Fin 2 ↦ TauCeti.haarProb G).prod
            (Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G)) := by
        refine ⟨hsplit_meas, ?_⟩
        refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
        change (Measure.pi fun _ : Fin (m + 2) × Fin 2 ↦ TauCeti.haarProb G).map splitGen
          (s ×ˢ t) = _
        rw [Measure.map_apply hsplit_meas (hs.prod ht)]
        have hpre : splitGen ⁻¹' (s ×ˢ t) = (fun a ↦ (fun p ↦ a (p.1.castSucc, p.2))) ⁻¹' s ∩
            (fun a ↦ (fun j ↦ a (Fin.last (m + 1), j))) ⁻¹' t := rfl
        have hind : IndepFun
            (fun a : Fin (m + 2) × Fin 2 → G ↦ fun p : Fin (m + 1) × Fin 2 ↦
              a (p.1.castSucc, p.2))
            (fun a : Fin (m + 2) × Fin 2 → G ↦ fun j : Fin 2 ↦ a (Fin.last (m + 1), j))
            (Measure.pi fun _ : Fin (m + 2) × Fin 2 ↦ TauCeti.haarProb G) := by
          have hi := iIndepFun_pi (fun _ : Fin (m + 2) × Fin 2 ↦ aemeasurable_id)
            (μ := fun _ ↦ TauCeti.haarProb G)
          have hdisj : Disjoint
              (Finset.univ.image (fun p : Fin (m + 1) × Fin 2 ↦ (p.1.castSucc, p.2)))
              (Finset.univ.image (fun j : Fin 2 ↦ (Fin.last (m + 1), j))) := by
            rw [Finset.disjoint_left]
            rintro ⟨i, j⟩ hi₁ hi₂
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at hi₁ hi₂
            rcases hi₁ with ⟨⟨i', _⟩, rfl, _⟩
            rcases hi₂ with ⟨_, hlast, _⟩
            exact Fin.castSucc_ne_last i' hlast.symm
          have hsub := hi.indepFun_finset _ _ hdisj (fun _ ↦ measurable_pi_apply _)
          let p₁ : (↥(Finset.univ.image (fun p : Fin (m + 1) × Fin 2 ↦ (p.1.castSucc, p.2))) →
              G) → Fin (m + 1) × Fin 2 → G :=
            fun f p ↦ f ⟨(p.1.castSucc, p.2), Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
          let p₂ : (↥(Finset.univ.image (fun j : Fin 2 ↦ (Fin.last (m + 1), j))) → G) →
              Fin 2 → G :=
            fun f j ↦ f ⟨(Fin.last (m + 1), j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
          have hp₁ : Measurable p₁ :=
            measurable_pi_iff.mpr fun p ↦ measurable_pi_apply _
          have hp₂ : Measurable p₂ :=
            measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
          exact hsub.comp hp₁ hp₂
        have hmap₁ : (Measure.pi fun _ : Fin (m + 2) × Fin 2 ↦ TauCeti.haarProb G).map
            (fun (a : Fin (m + 2) × Fin 2 → G) (p : Fin (m + 1) × Fin 2) ↦
              a (p.1.castSucc, p.2)) =
            Measure.pi fun _ : Fin (m + 1) × Fin 2 ↦ TauCeti.haarProb G := by
          refine (Measure.pi_eq fun s' hs' ↦ ?_).symm
          have hm₁ : Measurable
              (fun (a : Fin (m + 2) × Fin 2 → G) (p : Fin (m + 1) × Fin 2) ↦
                a (p.1.castSucc, p.2)) :=
            measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (p.1.castSucc, p.2)
          rw [Measure.map_apply hm₁ (MeasurableSet.univ_pi hs')]
          have hpre' : (fun (a : Fin (m + 2) × Fin 2 → G) (p : Fin (m + 1) × Fin 2) ↦
              a (p.1.castSucc, p.2)) ⁻¹' Set.univ.pi s' =
              Set.pi (Finset.univ.image (fun p : Fin (m + 1) × Fin 2 ↦ (p.1.castSucc, p.2)))
                (fun q ↦ Fin.lastCases (fun _ ↦ Set.univ) (fun i j ↦ s' (i, j)) q.1 q.2) := by
            ext a
            simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
              Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ha q ⟨p, hp⟩
              subst hp
              simpa using ha p
            · intro ha p
              have hq := ha (p.1.castSucc, p.2) ⟨p, rfl⟩
              simpa using hq
          rw [hpre', Measure.pi_pi_finset]
          have hinj : Function.Injective (fun p : Fin (m + 1) × Fin 2 ↦ (p.1.castSucc, p.2)) :=
            fun p q h ↦ by
              simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
              exact Prod.ext h.1 h.2
          rw [Finset.prod_image (fun p _ q _ hpq ↦ hinj hpq)]
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          simp
        have hmap₂ : (Measure.pi fun _ : Fin (m + 2) × Fin 2 ↦ TauCeti.haarProb G).map
            (fun (a : Fin (m + 2) × Fin 2 → G) (j : Fin 2) ↦ a (Fin.last (m + 1), j)) =
            Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G := by
          refine (Measure.pi_eq fun t' ht' ↦ ?_).symm
          have hm₂ : Measurable
              (fun (a : Fin (m + 2) × Fin 2 → G) (j : Fin 2) ↦ a (Fin.last (m + 1), j)) :=
            measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.last (m + 1), j)
          rw [Measure.map_apply hm₂ (MeasurableSet.univ_pi ht')]
          have hpre' : (fun (a : Fin (m + 2) × Fin 2 → G) (j : Fin 2) ↦
              a (Fin.last (m + 1), j)) ⁻¹' Set.univ.pi t' =
              Set.pi (Finset.univ.image (fun j : Fin 2 ↦ (Fin.last (m + 1), j)))
                (fun q ↦ t' q.2) := by
            ext a
            simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
              Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ha q ⟨j, rfl⟩
              exact ha j
            · intro ha j
              exact ha (Fin.last (m + 1), j) ⟨j, rfl⟩
          rw [hpre', Measure.pi_pi_finset]
          have hinj : Function.Injective (fun j : Fin 2 ↦ (Fin.last (m + 1), j)) :=
            fun j₁ j₂ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.2
          rw [Finset.prod_image (fun j₁ _ j₂ _ hj ↦ hinj hj)]
        have him := hind.measure_inter_preimage_eq_mul s t hs ht
        rw [hpre, him, ← Measure.map_apply (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hs,
          ← Measure.map_apply (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) ht,
          hmap₁, hmap₂]
      -- Step 1: express generalCubeMeasure G (m + 2) via `(simpleCubeMeasure G (m + 1)).prod ...`
      let comb : (Cube (m + 1) → G) × (Fin 2 → G) → Cube (m + 2) → G :=
        fun p v ↦ p.1 (fun i ↦ v i.castSucc) * p.2 (v (Fin.last (m + 1)))
      have hcomb_meas : Measurable comb := by
        refine measurable_pi_iff.mpr fun v ↦ ?_
        exact ((measurable_pi_apply (fun i : Fin (m + 1) ↦ v i.castSucc)).comp measurable_fst).mul
          ((measurable_pi_apply (v (Fin.last (m + 1)))).comp measurable_snd)
      have hgen_comp : generalCubeParam (m + 2) (G := G) =
          comb ∘ (Prod.map (generalCubeParam (m + 1)) id ∘ splitGen) := by
        funext a v
        simp only [Function.comp_apply, Prod.map_apply, id_eq, comb, splitGen,
          generalCubeParam_apply]
        exact orderedProd_castSucc (fun i ↦ a (i, v i))
      have hgen_meas_eq : generalCubeMeasure G (m + 2) =
          ((simpleCubeMeasure G (m + 1)).prod
            (Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G)).map comb := by
        have hsplit_map : (Measure.pi fun _ : Fin (m + 2) × Fin 2 ↦ TauCeti.haarProb G).map
            splitGen =
            (Measure.pi fun _ : Fin (m + 1) × Fin 2 ↦ TauCeti.haarProb G).prod
              (Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G) :=
          hgen_mp.map_eq
        rw [generalCubeMeasure_def, hgen_comp,
          ← Measure.map_map hcomb_meas ((measurable_generalCubeParam (m + 1)).prodMap
            measurable_id |>.comp hsplit_meas),
          ← Measure.map_map ((measurable_generalCubeParam (m + 1)).prodMap measurable_id)
            hsplit_meas,
          hsplit_map,
          ← Measure.map_prod_map _ _ (measurable_generalCubeParam (m + 1)) measurable_id,
          Measure.map_id, ← generalCubeMeasure_def, ← ih', simpleCubeMeasure_def]
      -- Step 2: rewrite `(b₀, b₁)` with `b₀ = b` and `b₁ = b * a_{k}` (i.e. `simpleCubeParam 1`)
      let stepOne : (Fin 2 → G) → Fin 2 → G := fun y j ↦ if j = 0 then y 0 else y 0 * y 1
      have hstepOne_meas : Measurable stepOne := by
        refine measurable_pi_iff.mpr fun j ↦ ?_
        by_cases hj : j = 0
        · simp only [stepOne, hj, ↓reduceIte]
          exact measurable_pi_apply 0
        · simp only [stepOne, hj, ↓reduceIte]
          exact (measurable_pi_apply 0).mul (measurable_pi_apply 1)
      have hstepOne_mp : MeasurePreserving stepOne
          (Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G)
          (Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G) := by
        refine ⟨hstepOne_meas, ?_⟩
        let e₂ : (Fin 2 → G) ≃ᵐ G × G := MeasurableEquiv.piFinTwo (fun _ ↦ G)
        have he₂ := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ TauCeti.haarProb G)
        have hskew : MeasurePreserving (fun p : G × G ↦ (p.1, p.1 * p.2))
            ((TauCeti.haarProb G).prod (TauCeti.haarProb G))
            ((TauCeti.haarProb G).prod (TauCeti.haarProb G)) :=
          MeasurePreserving.skew_product (MeasurePreserving.id (TauCeti.haarProb G))
            (measurable_fst.mul measurable_snd)
            (Filter.Eventually.of_forall fun x ↦
              (measurePreserving_mul_left (TauCeti.haarProb G) x).map_eq)
        have hstep_eq : stepOne = e₂.symm ∘ (fun p : G × G ↦ (p.1, p.1 * p.2)) ∘ e₂ := by
          funext y j
          fin_cases j
          · simp [stepOne, e₂, MeasurableEquiv.piFinTwo]
          · simp [stepOne, e₂, MeasurableEquiv.piFinTwo]
        rw [hstep_eq, ← Measure.map_map (he₂.symm _).measurable (hskew.measurable.comp he₂.1),
          ← Measure.map_map hskew.measurable he₂.1, he₂.map_eq, hskew.map_eq, (he₂.symm _).map_eq]
      -- Step 3: express simpleCubeMeasure G (m + 2) via conjugation invariance (Lemma 4.4)
      let comb₀ : (Fin (m + 2) → G) × (Fin 2 → G) → Cube (m + 2) → G :=
        fun p v ↦ comb (simpleCubeParam (m + 1) p.1, stepOne p.2) v
      have hcomb₀_eq : ∀ p : (Fin (m + 2) → G) × (Fin 2 → G), ∀ v : Cube (m + 2),
          comb₀ p v = (p.2 0 * groupConj (p.1 0) (p.2 0)) *
            orderedProd (fun i : Fin (m + 1) ↦
              groupConj (p.1 i.succ) (p.2 0) ^ (v i.castSucc : ℕ)) *
            (p.2 1) ^ (v (Fin.last (m + 1)) : ℕ) := by
        intro p v
        simp only [comb₀, comb, simpleCubeParam_apply, stepOne]
        rcases Fin.exists_fin_two.mp ⟨v (Fin.last (m + 1)), rfl⟩ with hv | hv
        · simp only [hv, ↓reduceIte, Fin.val_zero, pow_zero, mul_one]
          rw [mul_assoc, orderedProd_mul_eq_mul_orderedProd_groupConj]
          have hpow : (fun i : Fin (m + 1) ↦
              groupConj ((p.1 i.succ) ^ (v i.castSucc : ℕ)) (p.2 0)) =
              fun i : Fin (m + 1) ↦ groupConj (p.1 i.succ) (p.2 0) ^ (v i.castSucc : ℕ) := by
            funext i
            exact groupConj_npow _ _ _
          rw [hpow, groupConj_def]
          group
        · simp only [hv, Fin.val_one, pow_one]
          have hne : (1 : Fin 2) ≠ 0 := by decide
          simp only [hne, ↓reduceIte]
          have hleft : p.1 0 * orderedProd (fun i : Fin (m + 1) ↦
              p.1 i.succ ^ (v i.castSucc : ℕ)) * (p.2 0 * p.2 1) =
              (p.1 0 * orderedProd (fun i : Fin (m + 1) ↦
                p.1 i.succ ^ (v i.castSucc : ℕ)) * p.2 0) * p.2 1 := by group
          rw [hleft, mul_assoc (p.1 0), orderedProd_mul_eq_mul_orderedProd_groupConj]
          have hpow : (fun i : Fin (m + 1) ↦
              groupConj ((p.1 i.succ) ^ (v i.castSucc : ℕ)) (p.2 0)) =
              fun i : Fin (m + 1) ↦ groupConj (p.1 i.succ) (p.2 0) ^ (v i.castSucc : ℕ) := by
            funext i
            exact groupConj_npow _ _ _
          rw [hpow, groupConj_def]
          group
      let conjShift : (Fin (m + 2) → G) × (Fin 2 → G) → Fin (m + 3) → G :=
        fun p ↦ Fin.snoc (α := fun _ ↦ G) (Fin.cons (p.2 0 * groupConj (p.1 0) (p.2 0))
          (fun i : Fin (m + 1) ↦ groupConj (p.1 i.succ) (p.2 0))) (p.2 1)
      have hcomb₀_param : comb₀ = simpleCubeParam (m + 2) ∘ conjShift := by
        funext p v
        rw [hcomb₀_eq p v, Function.comp_apply, simpleCubeParam_apply]
        have h0 : conjShift p 0 = p.2 0 * groupConj (p.1 0) (p.2 0) := by
          simp [conjShift]
        have hsucc : (fun i : Fin (m + 2) ↦ conjShift p i.succ ^ (v i : ℕ)) =
            Fin.snoc (α := fun _ ↦ G)
              (fun i : Fin (m + 1) ↦ groupConj (p.1 i.succ) (p.2 0) ^ (v i.castSucc : ℕ))
              (p.2 1 ^ (v (Fin.last (m + 1)) : ℕ)) := by
          funext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [conjShift]
          · simp only [conjShift]
            change Fin.snoc (α := fun _ ↦ G)
                (Fin.cons (p.2 0 * groupConj (p.1 0) (p.2 0))
                  (fun i : Fin (m + 1) ↦ groupConj (p.1 i.succ) (p.2 0)))
                (p.2 1) (j.succ.castSucc) ^ (v j.castSucc : ℕ) = _
            rw [Fin.snoc_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
        rw [h0, hsucc, orderedProd_snoc, mul_assoc]
      let μ₁ : Measure (Fin (m + 2) → G) := Measure.pi fun _ : Fin (m + 2) ↦ TauCeti.haarProb G
      let μ₂ : Measure (Fin 2 → G) := Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G
      let μ₃ : Measure (Fin (m + 3) → G) := Measure.pi fun _ : Fin (m + 3) ↦ TauCeti.haarProb G
      have hconjShift_mp : MeasurePreserving conjShift (μ₁.prod μ₂) μ₃ := by
        let leftShift : G → (Fin (m + 2) → G) → (Fin (m + 2) → G) :=
          fun b x ↦ Fin.cons (b * groupConj (x 0) b) (fun i : Fin (m + 1) ↦ groupConj (x i.succ) b)
        have hleftShift_meas : Measurable (Function.uncurry leftShift) := by
          refine measurable_pi_iff.mpr fun i ↦ ?_
          refine Fin.cases ?_ (fun i' ↦ ?_) i
          · simp only [Function.uncurry, leftShift, Fin.cons_zero]
            have hfst : Measurable (fun p : G × (Fin (m + 2) → G) ↦ p.1) := measurable_fst
            have hx0 : Measurable (fun p : G × (Fin (m + 2) → G) ↦ p.2 0) :=
              (measurable_pi_apply 0).comp measurable_snd
            exact hfst.mul ((hfst.inv.mul hx0).mul hfst)
          · simp only [Function.uncurry, leftShift, Fin.cons_succ]
            have hfst : Measurable (fun p : G × (Fin (m + 2) → G) ↦ p.1) := measurable_fst
            have hxi : Measurable (fun p : G × (Fin (m + 2) → G) ↦ p.2 i'.succ) :=
              (measurable_pi_apply i'.succ).comp measurable_snd
            exact (hfst.inv.mul hxi).mul hfst
        have hleftShift_mp : ∀ b : G, MeasurePreserving (leftShift b) μ₁ μ₁ := by
          intro b
          have hleft_eq : leftShift b =
              (fun x : Fin (m + 2) → G ↦ Fin.cons (b * x 0) (fun i ↦ x i.succ)) ∘
              (fun (x : Fin (m + 2) → G) i ↦ groupConj (x i) b) := by
            funext x i
            refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp [leftShift]
          have hmul0 : MeasurePreserving
              (fun x : Fin (m + 2) → G ↦ Fin.cons (b * x 0) (fun i ↦ x i.succ)) μ₁ μ₁ := by
            have hcons_eq : (fun x : Fin (m + 2) → G ↦ Fin.cons (b * x 0) (fun i ↦ x i.succ)) =
                fun x i ↦ (if i = 0 then (b * ·) else id) (x i) := by
              funext x i
              refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp
            rw [hcons_eq]
            refine ⟨measurable_pi_iff.mpr fun i ↦ ?_, ?_⟩
            · refine Fin.cases ?_ (fun i' ↦ ?_) i
              · simp only [↓reduceIte]
                exact (measurable_const_mul b).comp (measurable_pi_apply (0 : Fin (m + 2)))
              · simpa using measurable_pi_apply i'.succ
            · rw [Measure.pi_map_pi]
              · congr 1
                ext1 i
                refine Fin.cases ?_ (fun i' ↦ ?_) i
                · simp [(measurePreserving_mul_left (TauCeti.haarProb G) b).map_eq]
                · simp [Measure.map_id]
              · refine Fin.cases ?_ (fun i' ↦ ?_)
                · exact (measurable_const_mul b).aemeasurable
                · exact aemeasurable_id
          rw [hleft_eq]
          exact hmul0.comp (measurePreserving_pi_groupConj (m + 2) b)
        let skewPair : (Fin (m + 2) → G) × (Fin 2 → G) → (Fin (m + 2) → G) × G :=
          fun p ↦ (leftShift (p.2 0) p.1, p.2 1)
        have hskew_pair : MeasurePreserving skewPair (μ₁.prod μ₂)
            (μ₁.prod (TauCeti.haarProb G)) := by
          have hs1 : MeasurePreserving
              (fun p : (Fin 2 → G) × (Fin (m + 2) → G) ↦
                (Function.eval (1 : Fin 2) p.1, leftShift (p.1 0) p.2))
              (μ₂.prod μ₁) ((TauCeti.haarProb G).prod μ₁) := by
            refine MeasurePreserving.skew_product
              (μa := μ₂) (μb := TauCeti.haarProb G) (μc := μ₁) (μd := μ₁)
              (f := Function.eval (1 : Fin 2)) (g := fun y x ↦ leftShift (y 0) x)
              (measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.haarProb G) 1) ?_ ?_
            · have hp : (Function.uncurry fun (y : Fin 2 → G) (x : Fin (m + 2) → G) ↦
                  leftShift (y 0) x) =
                  (Function.uncurry leftShift) ∘
                    (fun p : (Fin 2 → G) × (Fin (m + 2) → G) ↦ (p.1 0, p.2)) := rfl
              rw [hp]
              exact hleftShift_meas.comp
                (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)
            · exact Filter.Eventually.of_forall fun y ↦ (hleftShift_mp (y 0)).map_eq
          have hrew : skewPair = Prod.swap ∘
              (fun p : (Fin 2 → G) × (Fin (m + 2) → G) ↦
                (Function.eval (1 : Fin 2) p.1, leftShift (p.1 0) p.2)) ∘
              Prod.swap := by
            funext p
            rfl
          rw [hrew]
          exact (Measure.measurePreserving_swap).comp
            (hs1.comp Measure.measurePreserving_swap)
        let packSnoc : (Fin (m + 2) → G) × G → Fin (m + 3) → G := fun p ↦ Fin.snoc p.1 p.2
        have hpackSnoc : MeasurePreserving packSnoc (μ₁.prod (TauCeti.haarProb G)) μ₃ := by
          let e₃ : (Fin (m + 3) → G) ≃ᵐ G × (Fin (m + 2) → G) :=
            MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 3) ↦ G) (Fin.last (m + 2))
          have he₃ := MeasureTheory.measurePreserving_piFinSuccAbove
            (fun _ : Fin (m + 3) ↦ TauCeti.haarProb G) (Fin.last (m + 2))
          have hpack_eq : packSnoc = e₃.symm ∘ Prod.swap := by
            funext p j
            refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
              simp [packSnoc, e₃, MeasurableEquiv.piFinSuccAbove]
          rw [hpack_eq]
          exact (he₃.symm _).comp Measure.measurePreserving_swap
        have hconj_eq : conjShift = packSnoc ∘ skewPair := by
          funext p j
          rfl
        rw [hconj_eq]
        exact hpackSnoc.comp hskew_pair
      -- Now combine `hgen_meas_eq`, `hstepOne_mp`, and `hcomb₀_param`
      have hmid_eq : ((simpleCubeMeasure G (m + 1)).prod μ₂).map comb =
          (μ₁.prod μ₂).map comb₀ := by
        have hleft_mp : MeasurePreserving (Prod.map (simpleCubeParam (m + 1) (G := G)) stepOne)
            (μ₁.prod μ₂) ((simpleCubeMeasure G (m + 1)).prod μ₂) := by
          have h1 : MeasurePreserving (simpleCubeParam (m + 1) (G := G))
              μ₁ (simpleCubeMeasure G (m + 1)) :=
            ⟨measurable_simpleCubeParam (m + 1), rfl⟩
          exact h1.prod hstepOne_mp
        have hcomp_eq : comb₀ = comb ∘ Prod.map (simpleCubeParam (m + 1) (G := G)) stepOne := rfl
        rw [hcomp_eq, ← Measure.map_map hcomb_meas hleft_mp.measurable, hleft_mp.map_eq]
      rw [hgen_meas_eq, hmid_eq, hcomb₀_param,
        ← Measure.map_map (measurable_simpleCubeParam (m + 2)) hconjShift_mp.measurable,
        hconjShift_mp.map_eq, simpleCubeMeasure_def]

end RandomCubeMeasures

end Papers.arxiv_2407_07815
