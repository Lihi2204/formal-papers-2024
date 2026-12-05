module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Gerasimenko, "Towards kinetic
   equations of open systems of active soft matter", arXiv:2412.09137,
   https://arxiv.org/abs/2412.09137, DOI: https://doi.org/10.1007/978-3-031-77378-5_11. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_09137/README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2412_09137.Defs
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Reduced Observables, Marginalized States, and Mean-Value Duality

This module formalizes environment coordinate restrictions, the sequence-level Möbius transform
between unreduced observables `O = (O_{1+s})_{s ≥ 0}` and reduced observables
`B = (B_{1+s})_{s ≥ 0}` on `C_γ`, environment tail marginalization and the sequence `F` of reduced
distribution functions on `L^1_α`, and the mean-value duality identity
`(I, D)⁻¹ (O, D) = (B, F)`.

## Main declarations

- `Papers.arxiv_2412_09137.restrictEnv`, `Papers.arxiv_2412_09137.omitEnv`: restriction of
  `Config Ω s` to a subset `K : Finset (Fin s)` of environment indices or the complement of a
  single index `j : Fin (s + 1)`, with measurability and permutation-symmetry invariance lemmas.
- `Papers.arxiv_2412_09137.liftEnvSubsetCLM`, `Papers.arxiv_2412_09137.reducedObsTerm`,
  `Papers.arxiv_2412_09137.unreducedObsTerm`: sector-level alternating subset transform
  `B_{1+s}` and its inverse subset sum `O_{1+s}`, together with the bridge to the
  ordered-tuple expansion (`reducedObsTerm_eq_sum_emb`) and mutual inversion
  (`reducedObsTerm_unreducedObsTerm`, `unreducedObsTerm_reducedObsTerm`).
- `Papers.arxiv_2412_09137.toReducedObservable`,
  `Papers.arxiv_2412_09137.fromReducedObservable`: bounded mutually inverse transformations on
  `ObservableSeq Ω γ` satisfying norm bounds with factor `Real.exp γ`.
- `Papers.arxiv_2412_09137.marginalizeEnvTail`, `Papers.arxiv_2412_09137.toReducedState`:
  contractive `L^1` marginalization over `n` trailing environment coordinates, Fubini-symmetry
  pairing identities (`sectorPairing_marginalizeEnvTail`), and reduced state sequence `F ∈ L^1_α`.
- `Papers.arxiv_2412_09137.meanValue_eq_reduced_seqPairing`: exact equality of the grand-canonical
  mean value `(I, D)⁻¹ (O, D)` and the reduced duality pairing `(B, F)`.

## Source correspondence

Corresponds to Section 2 of V. I. Gerasimenko, *Towards kinetic equations of open systems of
active soft matter*, `arXiv:2412.09137` (`main.tex`, lines
365–394):
- Reduced observable expansion `\label{mo}` (`main.tex:376-382`): `reducedObsTerm`,
  `reducedObsTerm_eq_sum_emb`, `unreducedObsTerm`, `toReducedObservable`, `fromReducedObservable`.
- Reduced distribution functions (`main.tex:383-391`): `marginalizeEnvTail`, `toReducedState`,
  `summable_marginalizeEnvTail_terms`, `norm_toReducedState_le`.
- Mean-value duality `\label{avmar}` (`main.tex:368-372`, `392-394`):
  `meanValue_eq_reduced_seqPairing`, `meanValue_eq_reduced_seqPairing_of_one_lt`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal Finset Nat

namespace Papers.arxiv_2412_09137

/-! ### Configuration coordinate restrictions -/

section CoordinateRestrictions

/-- Restriction of a `(1 + s)`-entity configuration `x : Config Ω s` to the tracer entity and the
environment entities indexed in increasing order by `K : Finset (Fin s)`. -/
def restrictEnv {Ω : Type*} {s : ℕ} (K : Finset (Fin s)) (x : Config Ω s) : Config Ω #K :=
  (x.1, fun i ↦ x.2 (K.orderEmbOfFin rfl i))

/-- Unfolding identity for `restrictEnv`. -/
theorem restrictEnv_def {Ω : Type*} {s : ℕ} (K : Finset (Fin s)) :
    restrictEnv (Ω := Ω) K = fun x ↦ (x.1, fun i ↦ x.2 (K.orderEmbOfFin rfl i)) := by
  unfold restrictEnv
  rfl

@[simp] theorem restrictEnv_apply {Ω : Type*} {s : ℕ} (K : Finset (Fin s)) (x : Config Ω s) :
    restrictEnv K x = (x.1, fun i ↦ x.2 (K.orderEmbOfFin rfl i)) := by
  unfold restrictEnv
  rfl

/-- Restricting environment coordinates to `K : Finset (Fin s)` is measurable. -/
@[fun_prop] theorem measurable_restrictEnv {Ω : Type*} [MeasurableSpace Ω] {s : ℕ}
    (K : Finset (Fin s)) : Measurable (restrictEnv (Ω := Ω) K) :=
  measurable_fst.prodMk
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (K.orderEmbOfFin rfl i)).comp measurable_snd)

/-- Configuration obtained from `x : Config Ω (s + 1)` by omitting the `j`-th environment
entity while preserving the relative order of the remaining `s` environment entities. -/
def omitEnv {Ω : Type*} {s : ℕ} (j : Fin (s + 1)) (x : Config Ω (s + 1)) : Config Ω s :=
  (x.1, fun i ↦ x.2 (j.succAbove i))

/-- Unfolding identity for `omitEnv`. -/
theorem omitEnv_def {Ω : Type*} {s : ℕ} (j : Fin (s + 1)) :
    omitEnv (Ω := Ω) j = fun x ↦ (x.1, fun i ↦ x.2 (j.succAbove i)) := by
  unfold omitEnv
  rfl

@[simp] theorem omitEnv_apply {Ω : Type*} {s : ℕ} (j : Fin (s + 1)) (x : Config Ω (s + 1)) :
    omitEnv j x = (x.1, fun i ↦ x.2 (j.succAbove i)) := by
  unfold omitEnv
  rfl

/-- Omitting the `j`-th environment coordinate is measurable. -/
@[fun_prop] theorem measurable_omitEnv {Ω : Type*} [MeasurableSpace Ω] {s : ℕ}
    (j : Fin (s + 1)) : Measurable (omitEnv (Ω := Ω) j) :=
  measurable_fst.prodMk
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (j.succAbove i)).comp measurable_snd)

private lemma eq_rec_config {Ω : Type*} {m k : ℕ} (h : m = k) (y : Config Ω m) :
    (h ▸ y : Config Ω k) = (y.1, fun i ↦ y.2 (i.cast h.symm)) := by
  subst h
  rfl

private lemma apply_family_card_eq {Ω E : Type*} (F : ∀ m : ℕ, Config Ω m → E)
    {m k : ℕ} (h : m = k) (y : Config Ω m) :
    F m y = F k (h ▸ y) := by
  subst h
  rfl

/-- Any environment-symmetric function `g : Config Ω #K → E` takes the same value along any
injective enumeration `e : Fin #K ↪ Fin s` of `K` as along `restrictEnv K`. -/
theorem IsEnvSymmetric.eval_emb_eq_restrictEnv {Ω E : Type*} {s : ℕ}
    {K : Finset (Fin s)} {g : Config Ω #K → E} (hg : IsEnvSymmetric g)
    (e : Fin #K ↪ Fin s) (he : Finset.univ.map e = K) (x : Config Ω s) :
    g (x.1, fun i ↦ x.2 (e i)) = g (restrictEnv K x) := by
  let u : Fin #K → K := fun i ↦
    ⟨e i, (Finset.ext_iff.mp he (e i)).mp (Finset.mem_map_of_mem e (Finset.mem_univ i))⟩
  have hu_inj : Function.Injective u := fun i j hij ↦ e.injective (Subtype.ext_iff.mp hij)
  have hu_bij : Function.Bijective u :=
    (Fintype.bijective_iff_injective_and_card u).2 ⟨hu_inj, by simp⟩
  let σ : Equiv.Perm (Fin #K) :=
    (Equiv.ofBijective u hu_bij).trans (K.orderIsoOfFin rfl).toEquiv.symm
  have hσ : ∀ i : Fin #K, K.orderEmbOfFin rfl (σ i) = e i := fun i ↦ by
    change ((K.orderIsoOfFin rfl) ((K.orderIsoOfFin rfl).toEquiv.symm
      (Equiv.ofBijective u hu_bij i))).1 = e i
    simp [u]
  have hx : (x.1, fun i ↦ x.2 (e i)) = permuteEnv σ (restrictEnv K x) := by
    ext <;> simp [hσ]
  rw [hx, (isEnvSymmetric_iff g).mp hg σ (restrictEnv K x)]

/-- Casted variant of `IsEnvSymmetric.eval_emb_eq_restrictEnv` for `g : Config Ω m → E` when
`#K = m`. -/
theorem IsEnvSymmetric.eval_emb_eq_cast_restrictEnv {Ω E : Type*} {m s : ℕ}
    {g : Config Ω m → E} (hg : IsEnvSymmetric g) {K : Finset (Fin s)}
    (e : Fin m ↪ Fin s) (he : Finset.univ.map e = K) (hK : #K = m) (x : Config Ω s) :
    g (x.1, fun i ↦ x.2 (e i)) = g (hK ▸ restrictEnv K x) := by
  subst hK
  exact hg.eval_emb_eq_restrictEnv e he x

/-- Evaluating an environment-symmetric function on `omitEnv j x` agrees with restricting to
`Finset.univ.erase j`. -/
theorem IsEnvSymmetric.omitEnv_eq_restrictEnv_erase {Ω E : Type*} {s : ℕ}
    {g : Config Ω s → E} (hg : IsEnvSymmetric g) (j : Fin (s + 1))
    (hK : #(Finset.univ.erase j) = s) (x : Config Ω (s + 1)) :
    g (omitEnv j x) = g (hK ▸ restrictEnv (Finset.univ.erase j) x) := by
  have he : Finset.univ.map j.succAboveEmb = Finset.univ.erase j := by
    ext k
    simp [Fin.exists_succAbove_eq_iff]
  exact hg.eval_emb_eq_cast_restrictEnv j.succAboveEmb he hK x

/-- Restricting to `Finset.univ` leaves an environment-symmetric function unchanged. -/
theorem IsEnvSymmetric.restrictEnv_univ {Ω E : Type*} {s : ℕ}
    {g : Config Ω s → E} (hg : IsEnvSymmetric g)
    (hK : #(Finset.univ : Finset (Fin s)) = s) (x : Config Ω s) :
    g (hK ▸ restrictEnv Finset.univ x) = g x := by
  have h := hg.eval_emb_eq_cast_restrictEnv (Function.Embedding.refl (Fin s))
    Finset.map_refl hK x
  simpa using h.symm

/-- Permutation equivariance of `restrictEnv` under an environment-symmetric function `g`. -/
theorem IsEnvSymmetric.restrictEnv_permuteEnv {Ω E : Type*} {s : ℕ}
    (K : Finset (Fin s)) (σ : Equiv.Perm (Fin s))
    {g : Config Ω #K → E} (hg : IsEnvSymmetric g) (x : Config Ω s) :
    g (restrictEnv K (permuteEnv σ x)) =
      g (Finset.card_map σ.toEmbedding ▸ restrictEnv (K.map σ.toEmbedding) x) := by
  let e : Fin #K ↪ Fin s := (K.orderEmbOfFin rfl).toEmbedding.trans σ.toEmbedding
  have he : Finset.univ.map e = K.map σ.toEmbedding := by
    rw [← Finset.map_map, Finset.map_orderEmbOfFin_univ]
  simpa [e] using
    hg.eval_emb_eq_cast_restrictEnv e he (Finset.card_map σ.toEmbedding) x

/-- Family-level permutation equivariance of `restrictEnv`, avoiding cardinality casts. -/
theorem family_restrictEnv_permuteEnv {Ω E : Type*}
    (F : ∀ m : ℕ, Config Ω m → E) (hF : ∀ m, IsEnvSymmetric (F m))
    {s : ℕ} (σ : Equiv.Perm (Fin s)) (K : Finset (Fin s)) (x : Config Ω s) :
    F #K (restrictEnv K (permuteEnv σ x)) =
      F #(K.map σ.toEmbedding) (restrictEnv (K.map σ.toEmbedding) x) := by
  rw [(hF #K).restrictEnv_permuteEnv K σ x,
    ← apply_family_card_eq F (Finset.card_map σ.toEmbedding)]

/-- Summing symmetric sector functions over all subsets `K : Finset (Fin s)` produces an
environment-symmetric function on `Config Ω s`. -/
theorem isEnvSymmetric_sum_restrictEnv {Ω E : Type*} [AddCommMonoid E]
    (F : ∀ m : ℕ, Config Ω m → E) (hF : ∀ m, IsEnvSymmetric (F m)) (s : ℕ) :
    IsEnvSymmetric (fun x : Config Ω s ↦ ∑ K : Finset (Fin s), F #K (restrictEnv K x)) := by
  rw [isEnvSymmetric_iff]
  intro σ x
  simp_rw [family_restrictEnv_permuteEnv F hF σ _ x]
  exact Equiv.sum_comp (Equiv.finsetCongr σ) fun K ↦ F #K (restrictEnv K x)

end CoordinateRestrictions

/-! ### Reduced observables and Möbius inversion -/

noncomputable section ReducedObservables

section SectorTransforms

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Environment-symmetry of any sector observable `b : ObservableSector Ω n`. -/
theorem ObservableSector.isEnvSymmetric {n : ℕ} (b : ObservableSector Ω n) :
    IsEnvSymmetric b.1 :=
  (mem_observableSectorSubmodule Ω b.1).mp b.2

/-- Contractive continuous linear pullback lifting a bounded Borel observable on `#K` environment
entities to `s` environment entities via `restrictEnv K`. -/
def liftEnvSubsetCLM {s : ℕ} (K : Finset (Fin s)) :
    BoundedBorelMap (Config Ω #K) ℝ →L[ℝ] BoundedBorelMap (Config Ω s) ℝ :=
  BoundedBorelMap.compL (restrictEnv K) (measurable_restrictEnv K)

/-- Unfolding identity for `liftEnvSubsetCLM`. -/
theorem liftEnvSubsetCLM_def {s : ℕ} (K : Finset (Fin s)) :
    liftEnvSubsetCLM (Ω := Ω) K =
      BoundedBorelMap.compL (restrictEnv K) (measurable_restrictEnv K) := by
  unfold liftEnvSubsetCLM
  rfl

@[simp] theorem liftEnvSubsetCLM_apply {s : ℕ} (K : Finset (Fin s))
    (b : BoundedBorelMap (Config Ω #K) ℝ) (x : Config Ω s) :
    liftEnvSubsetCLM K b x = b (restrictEnv K x) := by
  unfold liftEnvSubsetCLM
  simp

/-- Operator norm bound `‖liftEnvSubsetCLM K‖ ≤ 1`. -/
theorem norm_liftEnvSubsetCLM_le {s : ℕ} (K : Finset (Fin s)) :
    ‖liftEnvSubsetCLM (Ω := Ω) K‖ ≤ 1 :=
  BoundedBorelMap.norm_compL_le (restrictEnv K) (measurable_restrictEnv K)

private lemma eval_finset_sum_boundedBorelMap {X ι : Type*} [MeasurableSpace X]
    (S : Finset ι) (f : ι → BoundedBorelMap X ℝ) (x : X) :
    (∑ i ∈ S, f i) x = ∑ i ∈ S, f i x := by
  have h := map_sum (BoundedBorelMap.evalCLM x) f S
  simpa only [BoundedBorelMap.evalCLM_apply] using h

/-- Sector `s` of the reduced observable sequence, given by the alternating subset
sum `∑_{K ⊆ Fin s} (-1)^{s - |K|} O_{1+|K|}(x|_K)`. -/
def reducedObsTerm (O : ∀ n, ObservableSector Ω n) (s : ℕ) : ObservableSector Ω s :=
  ⟨∑ K : Finset (Fin s), ((-1 : ℝ) ^ (s - #K)) • liftEnvSubsetCLM K (O #K).1, by
    rw [mem_observableSectorSubmodule, isEnvSymmetric_iff]
    intro σ x
    have hsym := isEnvSymmetric_sum_restrictEnv
      (fun m y ↦ (-1 : ℝ) ^ (s - m) * (O m).1 y)
      (fun m ↦ (O m).isEnvSymmetric.smul ((-1 : ℝ) ^ (s - m))) s
    simpa [eval_finset_sum_boundedBorelMap] using (isEnvSymmetric_iff _).mp hsym σ x⟩

@[simp] theorem reducedObsTerm_apply (O : ∀ n, ObservableSector Ω n) (s : ℕ) (x : Config Ω s) :
    (reducedObsTerm O s).1 x =
      ∑ K : Finset (Fin s), (-1 : ℝ) ^ (s - #K) * (O #K).1 (restrictEnv K x) := by
  unfold reducedObsTerm
  simp [eval_finset_sum_boundedBorelMap]

/-- Sector `s` of the inverse transform reconstructing an unreduced observable from reduced
observables via the upward subset sum `∑_{K ⊆ Fin s} B_{1+|K|}(x|_K)`. -/
def unreducedObsTerm (B : ∀ n, ObservableSector Ω n) (s : ℕ) : ObservableSector Ω s :=
  ⟨∑ K : Finset (Fin s), liftEnvSubsetCLM K (B #K).1, by
    rw [mem_observableSectorSubmodule, isEnvSymmetric_iff]
    intro σ x
    have hsym := isEnvSymmetric_sum_restrictEnv
      (fun m y ↦ (B m).1 y) (fun m ↦ (B m).isEnvSymmetric) s
    simpa [eval_finset_sum_boundedBorelMap] using (isEnvSymmetric_iff _).mp hsym σ x⟩

@[simp] theorem unreducedObsTerm_apply (B : ∀ n, ObservableSector Ω n) (s : ℕ) (x : Config Ω s) :
    (unreducedObsTerm B s).1 x =
      ∑ K : Finset (Fin s), (B #K).1 (restrictEnv K x) := by
  unfold unreducedObsTerm
  simp [eval_finset_sum_boundedBorelMap]

private lemma card_emb_fiber {n s : ℕ} (J : Finset (Fin s)) (hJ : #J = n) :
    #{e : Fin n ↪ Fin s | Finset.univ.map e = J} = n ! := by
  let embOfPerm : Equiv.Perm (Fin n) → {e : Fin n ↪ Fin s // Finset.univ.map e = J} := fun σ ↦
    ⟨σ.toEmbedding.trans (J.orderEmbOfFin hJ).toEmbedding, by
      rw [← Finset.map_map, Finset.univ_map_equiv_to_embedding, Finset.map_orderEmbOfFin_univ]⟩
  have hemb_inj : Function.Injective embOfPerm := by
    intro σ₁ σ₂ h
    apply Equiv.ext
    intro i
    have hi := DFunLike.congr_fun (Subtype.ext_iff.mp h) i
    exact (J.orderEmbOfFin hJ).injective hi
  have hemb_surj : Function.Surjective embOfPerm := by
    rintro ⟨e, he⟩
    let u : Fin n → J := fun i ↦
      ⟨e i, (Finset.ext_iff.mp he (e i)).mp (Finset.mem_map_of_mem e (Finset.mem_univ i))⟩
    have hu_inj : Function.Injective u := fun i j hij ↦ e.injective (Subtype.ext_iff.mp hij)
    have hu_bij : Function.Bijective u :=
      (Fintype.bijective_iff_injective_and_card u).2 ⟨hu_inj, by simp [hJ]⟩
    refine ⟨(Equiv.ofBijective u hu_bij).trans (J.orderIsoOfFin hJ).toEquiv.symm, ?_⟩
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    change ((J.orderIsoOfFin hJ) ((J.orderIsoOfFin hJ).toEquiv.symm
      (Equiv.ofBijective u hu_bij i))).1 = e i
    simp [u]
  have hcard := Fintype.card_of_bijective ⟨hemb_inj, hemb_surj⟩
  rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_subtype] at hcard
  exact hcard.symm

/-- Bridge between the subset definition `reducedObsTerm` and the printed ordered-tuple expansion
`\label{mo}` summing over `0 ≤ n ≤ s` and pairwise distinct indices `e : Fin n ↪ Fin s`
(`main.tex:377-380`). -/
theorem reducedObsTerm_eq_sum_emb (O : ∀ n, ObservableSector Ω n) (s : ℕ) (x : Config Ω s) :
    (reducedObsTerm O s).1 x =
      ∑ n ∈ Finset.range (s + 1), ((-1 : ℝ) ^ n / (n ! : ℝ)) *
        ∑ e : Fin n ↪ Fin s,
          (O #(Finset.univ \ Finset.univ.map e)).1
            (restrictEnv (Finset.univ \ Finset.univ.map e) x) := by
  let g : Finset (Fin s) → ℝ := fun J ↦
    (O #(Finset.univ \ J)).1 (restrictEnv (Finset.univ \ J) x)
  have hinner : ∀ n ∈ Finset.range (s + 1),
      ((-1 : ℝ) ^ n / (n ! : ℝ)) * (∑ e : Fin n ↪ Fin s, g (Finset.univ.map e)) =
        ∑ J ∈ (Finset.univ : Finset (Fin s)).powersetCard n, (-1 : ℝ) ^ #J * g J := by
    intro n _
    have hfib : (∑ e : Fin n ↪ Fin s, g (Finset.univ.map e)) =
        ∑ J ∈ (Finset.univ : Finset (Fin s)).powersetCard n,
          ∑ e ∈ Finset.univ.filter (fun e : Fin n ↪ Fin s ↦ Finset.univ.map e = J),
            g (Finset.univ.map e) := by
      refine (Finset.sum_fiberwise_of_maps_to (fun e _ ↦ ?_) _).symm
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by simp⟩
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hJn : #J = n := (Finset.mem_powersetCard.mp hJ).2
    have hsum_eq : (∑ e ∈ Finset.univ.filter (fun e : Fin n ↪ Fin s ↦ Finset.univ.map e = J),
        g (Finset.univ.map e)) = (n ! : ℝ) * g J := by
      calc (∑ e ∈ Finset.univ.filter (fun e : Fin n ↪ Fin s ↦ Finset.univ.map e = J),
              g (Finset.univ.map e))
          = ∑ _e ∈ Finset.univ.filter (fun e : Fin n ↪ Fin s ↦ Finset.univ.map e = J), g J :=
            Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
        _ = (n ! : ℝ) * g J := by
            rw [Finset.sum_const, card_emb_fiber J hJn, nsmul_eq_mul]
    have hfact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hsum_eq, hJn]
    field_simp [hfact]
  rw [Finset.sum_congr rfl hinner]
  have hpow : (∑ n ∈ Finset.range (s + 1),
      ∑ J ∈ (Finset.univ : Finset (Fin s)).powersetCard n, (-1 : ℝ) ^ #J * g J) =
      ∑ J : Finset (Fin s), (-1 : ℝ) ^ #J * g J := by
    trans ∑ n ∈ Finset.range (s + 1),
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin s) ↦ #J = n), (-1 : ℝ) ^ #J * g J
    · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext J
      simp [Finset.mem_powersetCard]
    · refine Finset.sum_fiberwise_of_maps_to (fun J _ ↦ ?_) _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact J.card_le_univ.trans_eq (Fintype.card_fin s)
  rw [hpow, reducedObsTerm_apply]
  refine Finset.sum_nbij' (fun J ↦ Finset.univ \ J) (fun K ↦ Finset.univ \ K)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun J _ ↦ by simp) (fun K _ ↦ by simp) (fun J _ ↦ ?_)
  dsimp only [g]
  have hsdiff : Finset.univ \ (Finset.univ \ J) = J := by simp
  have hcard : #(Finset.univ \ J) = s - #J := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hsdiff, hcard]

private lemma restrictEnv_restrictEnv_eval (F : ∀ n, ObservableSector Ω n) {s : ℕ}
    (K : Finset (Fin s)) (L : Finset (Fin #K)) (x : Config Ω s) :
    (F #L).1 (restrictEnv L (restrictEnv K x)) =
      (F #(L.map (K.orderEmbOfFin rfl).toEmbedding)).1
        (restrictEnv (L.map (K.orderEmbOfFin rfl).toEmbedding) x) := by
  let emb : Fin #L ↪ Fin s :=
    (L.orderEmbOfFin rfl).toEmbedding.trans (K.orderEmbOfFin rfl).toEmbedding
  have hemb : Finset.univ.map emb = L.map (K.orderEmbOfFin rfl).toEmbedding := by
    rw [← Finset.map_map, Finset.map_orderEmbOfFin_univ]
  have hcard : #(L.map (K.orderEmbOfFin rfl).toEmbedding) = #L := Finset.card_map _
  rw [apply_family_card_eq (fun m y ↦ (F m).1 y) hcard]
  simpa [emb] using (F #L).isEnvSymmetric.eval_emb_eq_cast_restrictEnv emb hemb hcard x

private lemma sum_restrictEnv_nested (F : ∀ n, ObservableSector Ω n) {s : ℕ}
    (K : Finset (Fin s)) (w : ℕ → ℝ) (x : Config Ω s) :
    (∑ L : Finset (Fin #K), w #L * (F #L).1 (restrictEnv L (restrictEnv K x))) =
      ∑ M ∈ K.powerset, w #M * (F #M).1 (restrictEnv M x) := by
  let emb := (K.orderEmbOfFin rfl).toEmbedding
  refine Finset.sum_nbij' (fun L ↦ L.map emb)
    (fun M ↦ M.preimage emb emb.injective.injOn)
    (fun L _ ↦ ?_)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun L _ ↦ by simp)
    (fun M hM ↦ ?_)
    (fun L _ ↦ ?_)
  · rw [Finset.mem_powerset]
    intro a ha
    rcases Finset.mem_map.mp ha with ⟨i, _, rfl⟩
    exact Finset.orderEmbOfFin_mem K rfl i
  · ext a
    simp only [Finset.mem_map, Finset.mem_preimage]
    refine ⟨fun ⟨i, hi, hia⟩ ↦ hia ▸ hi, fun ha ↦ ?_⟩
    have haK : a ∈ Finset.univ.map emb := by
      simpa [emb, Finset.map_orderEmbOfFin_univ] using Finset.mem_powerset.mp hM ha
    rcases Finset.mem_map.mp haK with ⟨i, _, rfl⟩
    exact ⟨i, ha, rfl⟩
  · congr 1
    · rw [Finset.card_map]
    · exact restrictEnv_restrictEnv_eval F K L x

private lemma sum_powerset_neg_one_pow_real {α : Type*} [DecidableEq α] (S : Finset α) :
    (∑ D ∈ S.powerset, (-1 : ℝ) ^ #D) = if S = ∅ then 1 else 0 := by
  have h := congrArg (Int.cast (R := ℝ)) (Finset.sum_powerset_neg_one_pow_card (x := S))
  simpa [Int.cast_sum, apply_ite (Int.cast (R := ℝ))] using h

private lemma sum_powerset_interchange {s : ℕ} (c : Finset (Fin s) → Finset (Fin s) → ℝ)
    (f : Finset (Fin s) → ℝ)
    (hc : ∀ M : Finset (Fin s),
      (∑ K ∈ Finset.univ.filter (fun K : Finset (Fin s) ↦ M ⊆ K), c K M) =
        ∑ D ∈ (Finset.univ \ M).powerset, (-1 : ℝ) ^ #D) :
    (∑ K : Finset (Fin s), ∑ M ∈ K.powerset, c K M * f M) = f Finset.univ := by
  have hite : ∀ K : Finset (Fin s),
      (∑ M ∈ K.powerset, c K M * f M) =
        ∑ M : Finset (Fin s), if M ⊆ K then c K M * f M else 0 := fun K ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext M; simp) fun _ _ ↦ rfl
  simp_rw [hite]
  rw [Finset.sum_comm]
  have hinner : ∀ M : Finset (Fin s),
      (∑ K : Finset (Fin s), if M ⊆ K then c K M * f M else 0) =
        (if M = Finset.univ then 1 else 0) * f M := fun M ↦ by
    rw [← Finset.sum_filter, ← Finset.sum_mul, hc M, sum_powerset_neg_one_pow_real]
    have hiff : Finset.univ \ M = ∅ ↔ M = Finset.univ :=
      Finset.sdiff_eq_empty_iff_subset.trans
        ⟨Finset.Subset.antisymm (Finset.subset_univ M), fun h ↦ h ▸ Finset.Subset.refl _⟩
    simp [hiff]
  simp [hinner]

private lemma sum_alternating_upper_powerset {s : ℕ} (f : Finset (Fin s) → ℝ) :
    (∑ K : Finset (Fin s), (-1 : ℝ) ^ (s - #K) * ∑ M ∈ K.powerset, f M) = f Finset.univ := by
  simp_rw [Finset.mul_sum]
  refine sum_powerset_interchange (fun K _ ↦ (-1 : ℝ) ^ (s - #K)) f fun M ↦ ?_
  refine Finset.sum_nbij' (fun K ↦ Finset.univ \ K) (fun D ↦ Finset.univ \ D)
    (fun K hK ↦ Finset.mem_powerset.2
      (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.mem_filter.1 hK).2))
    (fun D hD ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a haM ↦ Finset.mem_sdiff.2
      ⟨Finset.mem_univ a, fun haD ↦ (Finset.mem_sdiff.1 (Finset.mem_powerset.1 hD haD)).2 haM⟩⟩)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) fun K _ ↦ ?_
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

private lemma sum_upper_alternating_powerset {s : ℕ} (f : Finset (Fin s) → ℝ) :
    (∑ K : Finset (Fin s), ∑ M ∈ K.powerset, (-1 : ℝ) ^ (#K - #M) * f M) = f Finset.univ := by
  refine sum_powerset_interchange (fun K M ↦ (-1 : ℝ) ^ (#K - #M)) f fun M ↦ ?_
  refine Finset.sum_nbij' (fun K ↦ K \ M) (fun D ↦ M ∪ D)
    (fun K _ ↦ Finset.mem_powerset.2
      (Finset.sdiff_subset_sdiff (Finset.subset_univ K) (Finset.Subset.refl _)))
    (fun _ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
    (fun K hK ↦ Finset.union_sdiff_of_subset (Finset.mem_filter.1 hK).2)
    (fun D hD ↦ Finset.union_sdiff_cancel_left
      (Disjoint.mono_right (Finset.mem_powerset.1 hD) disjoint_sdiff_self_right))
    fun K hK ↦ ?_
  rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.mem_filter.1 hK).2]

/-- Applying `reducedObsTerm` after `unreducedObsTerm` recovers every observable sector `B s`. -/
@[simp] theorem reducedObsTerm_unreducedObsTerm (B : ∀ n, ObservableSector Ω n) (s : ℕ) :
    reducedObsTerm (unreducedObsTerm B) s = B s := by
  apply Subtype.ext
  ext x
  rw [reducedObsTerm_apply]
  have hnest : ∀ K : Finset (Fin s),
      (unreducedObsTerm B #K).1 (restrictEnv K x) =
        ∑ M ∈ K.powerset, (B #M).1 (restrictEnv M x) := fun K ↦ by
    simpa using sum_restrictEnv_nested B K (fun _ ↦ 1) x
  simp_rw [hnest]
  rw [sum_alternating_upper_powerset (fun M ↦ (B #M).1 (restrictEnv M x))]
  have hcard : #(Finset.univ : Finset (Fin s)) = s := by simp
  rw [apply_family_card_eq (fun m y ↦ (B m).1 y) hcard,
    (B s).isEnvSymmetric.restrictEnv_univ hcard x]

/-- Applying `unreducedObsTerm` after `reducedObsTerm` recovers every observable sector `O s`. -/
@[simp] theorem unreducedObsTerm_reducedObsTerm (O : ∀ n, ObservableSector Ω n) (s : ℕ) :
    unreducedObsTerm (reducedObsTerm O) s = O s := by
  apply Subtype.ext
  ext x
  rw [unreducedObsTerm_apply]
  have hnest : ∀ K : Finset (Fin s),
      (reducedObsTerm O #K).1 (restrictEnv K x) =
        ∑ M ∈ K.powerset, (-1 : ℝ) ^ (#K - #M) * (O #M).1 (restrictEnv M x) := fun K ↦ by
    rw [reducedObsTerm_apply]
    exact sum_restrictEnv_nested O K (fun m ↦ (-1 : ℝ) ^ (#K - m)) x
  simp_rw [hnest]
  rw [sum_upper_alternating_powerset (fun M ↦ (O #M).1 (restrictEnv M x))]
  have hcard : #(Finset.univ : Finset (Fin s)) = s := by simp
  rw [apply_family_card_eq (fun m y ↦ (O m).1 y) hcard,
    (O s).isEnvSymmetric.restrictEnv_univ hcard x]

end SectorTransforms

section SequenceTransforms

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma norm_subset_sum_le (F : ∀ n, ObservableSector Ω n) (s : ℕ) (w : ℕ → ℝ)
    (hw : ∀ k, |w k| ≤ 1) :
    ‖∑ K : Finset (Fin s), (w #K) • liftEnvSubsetCLM K (F #K).1‖ ≤
      ∑ k ∈ Finset.range (s + 1), (s.choose k : ℝ) * ‖F k‖ := by
  calc ‖∑ K : Finset (Fin s), (w #K) • liftEnvSubsetCLM K (F #K).1‖
      ≤ ∑ K : Finset (Fin s), ‖(w #K) • liftEnvSubsetCLM K (F #K).1‖ := norm_sum_le _ _
    _ ≤ ∑ K : Finset (Fin s), ‖F #K‖ := by
        refine Finset.sum_le_sum fun K _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        calc |w #K| * ‖liftEnvSubsetCLM K (F #K).1‖
            ≤ 1 * ‖liftEnvSubsetCLM K (F #K).1‖ :=
              mul_le_mul_of_nonneg_right (hw #K) (_root_.norm_nonneg _)
          _ ≤ 1 * (‖liftEnvSubsetCLM (Ω := Ω) K‖ * ‖(F #K).1‖) := by
              rw [one_mul, one_mul]
              exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (1 * ‖F #K‖) := by
              rw [one_mul, one_mul]
              exact mul_le_mul_of_nonneg_right (norm_liftEnvSubsetCLM_le K) (_root_.norm_nonneg _)
          _ = ‖F #K‖ := by ring
    _ = ∑ k ∈ Finset.range (s + 1), (s.choose k : ℝ) * ‖F k‖ := by
        have hpow := Finset.sum_powerset_apply_card (fun k ↦ ‖F k‖)
          (x := (Finset.univ : Finset (Fin s)))
        simpa [Finset.powerset_univ, nsmul_eq_mul] using hpow

private lemma weighted_binomial_norm_le {γ : ℝ} {hγ : 0 < γ} (F : ObservableSeq Ω γ hγ) (s : ℕ) :
    (γ ^ s / (s ! : ℝ)) * (∑ k ∈ Finset.range (s + 1), (s.choose k : ℝ) * ‖F.term k‖) ≤
      Real.exp γ * F.norm := by
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (s + 1),
      (γ ^ s / (s ! : ℝ)) * ((s.choose k : ℝ) * ‖F.term k‖) ≤
        (γ ^ (s - k) / ((s - k)! : ℝ)) * F.norm := by
    intro k hk
    have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchoose : (s.choose k : ℝ) * (k ! : ℝ) * ((s - k)! : ℝ) = (s ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hks
    have hchoose_ne : (s.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hks).ne'
    have hpow : γ ^ s = γ ^ (s - k) * γ ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hks]
    have hsfact : (s ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hkfact : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hskfact : ((s - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - k))
    have hrewrite : (γ ^ s / (s ! : ℝ)) * ((s.choose k : ℝ) * ‖F.term k‖) =
        (γ ^ (s - k) / ((s - k)! : ℝ)) * ((γ ^ k / (k ! : ℝ)) * ‖F.term k‖) := by
      rw [hpow, ← hchoose]
      field_simp [hsfact, hkfact, hskfact, hchoose_ne]
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_left (F.weight_mul_term_norm_le k) (by positivity)
  have hrefl : (∑ k ∈ Finset.range (s + 1), γ ^ (s - k) / ((s - k)! : ℝ)) =
      ∑ j ∈ Finset.range (s + 1), γ ^ j / (j ! : ℝ) := by
    simpa using Finset.sum_range_reflect (fun j ↦ γ ^ j / (j ! : ℝ)) (s + 1)
  calc ∑ k ∈ Finset.range (s + 1), (γ ^ s / (s ! : ℝ)) * ((s.choose k : ℝ) * ‖F.term k‖)
      ≤ ∑ k ∈ Finset.range (s + 1), (γ ^ (s - k) / ((s - k)! : ℝ)) * F.norm :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range (s + 1), γ ^ j / (j ! : ℝ)) * F.norm := by
        rw [← Finset.sum_mul, hrefl]
    _ ≤ Real.exp γ * F.norm :=
        mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg hγ.le (s + 1)) F.norm_nonneg

private lemma norm_reducedObsTerm_le (O : ∀ n, ObservableSector Ω n) (s : ℕ) :
    ‖reducedObsTerm O s‖ ≤ ∑ k ∈ Finset.range (s + 1), (s.choose k : ℝ) * ‖O k‖ := by
  unfold reducedObsTerm
  exact norm_subset_sum_le O s (fun k ↦ (-1 : ℝ) ^ (s - k)) (fun k ↦ by simp)

private lemma norm_unreducedObsTerm_le (B : ∀ n, ObservableSector Ω n) (s : ℕ) :
    ‖unreducedObsTerm B s‖ ≤ ∑ k ∈ Finset.range (s + 1), (s.choose k : ℝ) * ‖B k‖ := by
  unfold unreducedObsTerm
  change ‖∑ K : Finset (Fin s), liftEnvSubsetCLM K (B #K).1‖ ≤ _
  have h := norm_subset_sum_le B s (fun _ ↦ 1) (fun _ ↦ by simp)
  simpa only [one_smul] using h

/-- Sequence-level reduced observable transform `O ↦ B` on `ObservableSeq Ω γ hγ`. -/
def toReducedObservable {γ : ℝ} {hγ : 0 < γ} (O : ObservableSeq Ω γ hγ) :
    ObservableSeq Ω γ hγ where
  term := reducedObsTerm O.term
  bddAbove := by
    refine ⟨Real.exp γ * O.norm, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (mul_le_mul_of_nonneg_left (norm_reducedObsTerm_le O.term s) (by positivity)).trans
      (weighted_binomial_norm_le O s)

/-- Unfolding identity for `toReducedObservable`. -/
theorem toReducedObservable_def {γ : ℝ} {hγ : 0 < γ} (O : ObservableSeq Ω γ hγ) :
    (toReducedObservable O).term = reducedObsTerm O.term := by
  unfold toReducedObservable
  rfl

@[simp] theorem toReducedObservable_term {γ : ℝ} {hγ : 0 < γ} (O : ObservableSeq Ω γ hγ) (s : ℕ) :
    (toReducedObservable O).term s = reducedObsTerm O.term s := by
  unfold toReducedObservable
  rfl

/-- Norm bound `‖toReducedObservable O‖_{C_γ} ≤ exp(γ) * ‖O‖_{C_γ}`. -/
theorem norm_toReducedObservable_le {γ : ℝ} {hγ : 0 < γ} (O : ObservableSeq Ω γ hγ) :
    (toReducedObservable O).norm ≤ Real.exp γ * O.norm := by
  rw [ObservableSeq.norm_le_iff]
  intro s
  rw [toReducedObservable_term]
  exact (mul_le_mul_of_nonneg_left (norm_reducedObsTerm_le O.term s) (by positivity)).trans
    (weighted_binomial_norm_le O s)

/-- Inverse sequence-level transform `B ↦ O` on `ObservableSeq Ω γ hγ`. -/
def fromReducedObservable {γ : ℝ} {hγ : 0 < γ} (B : ObservableSeq Ω γ hγ) :
    ObservableSeq Ω γ hγ where
  term := unreducedObsTerm B.term
  bddAbove := by
    refine ⟨Real.exp γ * B.norm, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (mul_le_mul_of_nonneg_left (norm_unreducedObsTerm_le B.term s) (by positivity)).trans
      (weighted_binomial_norm_le B s)

/-- Unfolding identity for `fromReducedObservable`. -/
theorem fromReducedObservable_def {γ : ℝ} {hγ : 0 < γ} (B : ObservableSeq Ω γ hγ) :
    (fromReducedObservable B).term = unreducedObsTerm B.term := by
  unfold fromReducedObservable
  rfl

@[simp] theorem fromReducedObservable_term {γ : ℝ} {hγ : 0 < γ} (B : ObservableSeq Ω γ hγ)
    (s : ℕ) :
    (fromReducedObservable B).term s = unreducedObsTerm B.term s := by
  unfold fromReducedObservable
  rfl

/-- Norm bound `‖fromReducedObservable B‖_{C_γ} ≤ exp(γ) * ‖B‖_{C_γ}`. -/
theorem norm_fromReducedObservable_le {γ : ℝ} {hγ : 0 < γ} (B : ObservableSeq Ω γ hγ) :
    (fromReducedObservable B).norm ≤ Real.exp γ * B.norm := by
  rw [ObservableSeq.norm_le_iff]
  intro s
  rw [fromReducedObservable_term]
  exact (mul_le_mul_of_nonneg_left (norm_unreducedObsTerm_le B.term s) (by positivity)).trans
    (weighted_binomial_norm_le B s)

/-- Left inverse identity `toReducedObservable ∘ fromReducedObservable = id` on `C_γ`. -/
@[simp] theorem toReducedObservable_fromReducedObservable {γ : ℝ} {hγ : 0 < γ}
    (B : ObservableSeq Ω γ hγ) :
    toReducedObservable (fromReducedObservable B) = B := by
  ext s
  rw [toReducedObservable_term, fromReducedObservable_def, reducedObsTerm_unreducedObsTerm]

/-- Right inverse identity `fromReducedObservable ∘ toReducedObservable = id` on `C_γ`. -/
@[simp] theorem fromReducedObservable_toReducedObservable {γ : ℝ} {hγ : 0 < γ}
    (O : ObservableSeq Ω γ hγ) :
    fromReducedObservable (toReducedObservable O) = O := by
  ext s
  rw [fromReducedObservable_term, toReducedObservable_def, unreducedObsTerm_reducedObsTerm]

end SequenceTransforms

end ReducedObservables

/-! ### Environment tail marginalization and reduced distribution functions -/

noncomputable section MarginalizationAndDuality

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]

private def joinConfigEquiv (s n : ℕ) : Config Ω s × (Fin n → Ω) ≃ᵐ Config Ω (s + n) :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl Ω).prodCongr
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin s ⊕ Fin n ↦ Ω)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (s + n) ↦ Ω) finSumFinEquiv)))

private lemma joinConfigEquiv_apply (s n : ℕ) (y : Config Ω s) (z : Fin n → Ω) :
    joinConfigEquiv (Ω := Ω) s n (y, z) = (y.1, Fin.addCases y.2 z) := by
  ext1
  · rfl
  · ext k
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · change ((Equiv.piCongrLeft (fun _ : Fin (s + n) ↦ Ω) finSumFinEquiv) (Sum.elim y.2 z))
        (finSumFinEquiv (Sum.inl i)) = Fin.addCases y.2 z (finSumFinEquiv (Sum.inl i))
      rw [Equiv.piCongrLeft_apply_apply]
      simp
    · change ((Equiv.piCongrLeft (fun _ : Fin (s + n) ↦ Ω) finSumFinEquiv) (Sum.elim y.2 z))
        (finSumFinEquiv (Sum.inr j)) = Fin.addCases y.2 z (finSumFinEquiv (Sum.inr j))
      rw [Equiv.piCongrLeft_apply_apply]
      simp

private lemma joinConfigEquiv_castAdd (s n : ℕ) (p : Config Ω s × (Fin n → Ω)) :
    ((joinConfigEquiv (Ω := Ω) s n p).1,
      fun i : Fin s ↦ (joinConfigEquiv (Ω := Ω) s n p).2 (Fin.castAdd n i)) = p.1 := by
  rcases p with ⟨y, z⟩
  rw [joinConfigEquiv_apply]
  ext <;> simp

private def extendPermTail {s n : ℕ} (σ : Equiv.Perm (Fin s)) : Equiv.Perm (Fin (s + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin n))).trans finSumFinEquiv)

private lemma joinConfigEquiv_permuteEnv {s n : ℕ} (σ : Equiv.Perm (Fin s))
    (y : Config Ω s) (z : Fin n → Ω) :
    joinConfigEquiv (Ω := Ω) s n (permuteEnv σ y, z) =
      permuteEnv (extendPermTail σ) (joinConfigEquiv (Ω := Ω) s n (y, z)) := by
  rw [joinConfigEquiv_apply, joinConfigEquiv_apply, permuteEnv_apply, permuteEnv_apply]
  refine Prod.ext rfl (funext fun k ↦ ?_)
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp [extendPermTail]

private def permuteEnvMeasurableEquiv {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Config Ω m ≃ᵐ Config Ω m where
  toFun := permuteEnv σ
  invFun := permuteEnv σ.symm
  left_inv := permuteEnv_symm_apply σ
  right_inv x := by simp
  measurable_toFun := measurable_permuteEnv σ
  measurable_invFun := measurable_permuteEnv σ.symm

private lemma integrable_bounded_comp_mul_l1 {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} (b : BoundedBorelMap Y ℝ) {g : X → Y} (hg : Measurable g) (f : Lp ℝ 1 ν) :
    Integrable (fun x ↦ b (g x) * f x) ν := by
  refine ((L1.integrable_coeFn f).norm.const_mul ‖b‖).mono'
    ((b.measurable.comp hg).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (BoundedBorelMap.norm_coe_le_norm b (g x)) (_root_.norm_nonneg _)

private lemma measurePreserving_joinConfigEquiv (s n : ℕ) :
    MeasurePreserving (joinConfigEquiv (Ω := Ω) s n)
      ((configMeasure μ s).prod (Measure.pi fun _ : Fin n ↦ μ))
      (configMeasure μ (s + n)) := by
  rw [configMeasure_def, configMeasure_def]
  have h1 : MeasurePreserving MeasurableEquiv.prodAssoc
      ((μ.prod (Measure.pi fun _ : Fin s ↦ μ)).prod (Measure.pi fun _ : Fin n ↦ μ))
      (μ.prod ((Measure.pi fun _ : Fin s ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ))) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have h2 : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin s ⊕ Fin n ↦ Ω)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (s + n) ↦ Ω) finSumFinEquiv))
      ((Measure.pi fun _ : Fin s ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ))
      (Measure.pi fun _ : Fin (s + n) ↦ μ) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (s + n) ↦ μ) finSumFinEquiv).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin s ⊕ Fin n ↦ μ))
  exact ((MeasurePreserving.id μ).prod h2).comp h1

private lemma integrable_comp_joinConfigEquiv (s n : ℕ) (F : Lp ℝ 1 (configMeasure μ (s + n))) :
    Integrable (fun p : Config Ω s × (Fin n → Ω) ↦ F (joinConfigEquiv s n p))
      ((configMeasure μ s).prod (Measure.pi fun _ : Fin n ↦ μ)) :=
  ((measurePreserving_joinConfigEquiv μ s n).integrable_comp_emb
    (joinConfigEquiv (Ω := Ω) s n).measurableEmbedding).2 (L1.integrable_coeFn F)

private def rawMarginalizeFun (s n : ℕ) (F : Lp ℝ 1 (configMeasure μ (s + n))) :
    Lp ℝ 1 (configMeasure μ s) :=
  (integrable_comp_joinConfigEquiv μ s n F).integral_prod_left.toL1
    (fun y : Config Ω s ↦
      ∫ z : Fin n → Ω, F (joinConfigEquiv s n (y, z)) ∂(Measure.pi fun _ : Fin n ↦ μ))

private lemma coeFn_rawMarginalizeFun (s n : ℕ) (F : Lp ℝ 1 (configMeasure μ (s + n))) :
    (rawMarginalizeFun μ s n F : Config Ω s → ℝ) =ᵐ[configMeasure μ s]
      fun y ↦ ∫ z : Fin n → Ω, F (joinConfigEquiv s n (y, z)) ∂(Measure.pi fun _ : Fin n ↦ μ) :=
  (integrable_comp_joinConfigEquiv μ s n F).integral_prod_left.coeFn_toL1

private lemma norm_rawMarginalizeFun_le (s n : ℕ) (F : Lp ℝ 1 (configMeasure μ (s + n))) :
    ‖rawMarginalizeFun μ s n F‖ ≤ 1 * ‖F‖ := by
  rw [one_mul, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  have hF := integrable_comp_joinConfigEquiv μ s n F
  have hnorm_eq : (∫ y : Config Ω s, ‖(rawMarginalizeFun μ s n F) y‖ ∂(configMeasure μ s)) =
      ∫ y : Config Ω s,
        ‖∫ z : Fin n → Ω, F (joinConfigEquiv s n (y, z))
          ∂(Measure.pi fun _ : Fin n ↦ μ)‖ ∂(configMeasure μ s) :=
    integral_congr_ae ((coeFn_rawMarginalizeFun μ s n F).mono fun _ hy ↦ congrArg norm hy)
  rw [hnorm_eq]
  calc (∫ y : Config Ω s,
          ‖∫ z : Fin n → Ω, F (joinConfigEquiv s n (y, z))
            ∂(Measure.pi fun _ : Fin n ↦ μ)‖ ∂(configMeasure μ s))
      ≤ ∫ y : Config Ω s,
          (∫ z : Fin n → Ω, ‖F (joinConfigEquiv s n (y, z))‖
            ∂(Measure.pi fun _ : Fin n ↦ μ)) ∂(configMeasure μ s) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ _root_.norm_nonneg _)
          hF.norm.integral_prod_left (Eventually.of_forall fun _ ↦ norm_integral_le_integral_norm _)
    _ = ∫ p : Config Ω s × (Fin n → Ω), ‖F (joinConfigEquiv s n p)‖
          ∂((configMeasure μ s).prod (Measure.pi fun _ : Fin n ↦ μ)) :=
        (integral_prod _ hF.norm).symm
    _ = ∫ x : Config Ω (s + n), ‖F x‖ ∂(configMeasure μ (s + n)) :=
        (measurePreserving_joinConfigEquiv μ s n).integral_comp
          (joinConfigEquiv (Ω := Ω) s n).measurableEmbedding (fun x ↦ ‖F x‖)

private def rawMarginalizeCLM (s n : ℕ) :
    Lp ℝ 1 (configMeasure μ (s + n)) →L[ℝ] Lp ℝ 1 (configMeasure μ s) :=
  LinearMap.mkContinuous
    { toFun := rawMarginalizeFun μ s n
      map_add' := fun F G ↦ by
        apply Lp.ext_iff.2
        have hprod_ae : (fun p : Config Ω s × (Fin n → Ω) ↦ (F + G) (joinConfigEquiv s n p))
            =ᵐ[(configMeasure μ s).prod (Measure.pi fun _ : Fin n ↦ μ)]
            fun p ↦ F (joinConfigEquiv s n p) + G (joinConfigEquiv s n p) :=
          (measurePreserving_joinConfigEquiv μ s n).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_add F G)
        filter_upwards [coeFn_rawMarginalizeFun μ s n (F + G),
          coeFn_rawMarginalizeFun μ s n F, coeFn_rawMarginalizeFun μ s n G,
          Lp.coeFn_add (rawMarginalizeFun μ s n F) (rawMarginalizeFun μ s n G),
          Measure.ae_ae_of_ae_prod hprod_ae,
          (integrable_comp_joinConfigEquiv μ s n F).prod_right_ae,
          (integrable_comp_joinConfigEquiv μ s n G).prod_right_ae] with
          y hyFG hyF hyG hyadd hyprod hyIntF hyIntG
        rw [hyFG, hyadd, Pi.add_apply, hyF, hyG, ← integral_add hyIntF hyIntG]
        exact integral_congr_ae hyprod
      map_smul' := fun c F ↦ by
        apply Lp.ext_iff.2
        have hprod_ae : (fun p : Config Ω s × (Fin n → Ω) ↦ (c • F) (joinConfigEquiv s n p))
            =ᵐ[(configMeasure μ s).prod (Measure.pi fun _ : Fin n ↦ μ)]
            fun p ↦ c * F (joinConfigEquiv s n p) :=
          (measurePreserving_joinConfigEquiv μ s n).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_smul c F)
        filter_upwards [coeFn_rawMarginalizeFun μ s n (c • F),
          coeFn_rawMarginalizeFun μ s n F,
          Lp.coeFn_smul c (rawMarginalizeFun μ s n F),
          Measure.ae_ae_of_ae_prod hprod_ae] with y hycF hyF hysmul hyprod
        rw [RingHom.id_apply, hycF, hysmul, Pi.smul_apply, smul_eq_mul, hyF, ← integral_const_mul]
        exact integral_congr_ae hyprod }
    1 (norm_rawMarginalizeFun_le μ s n)

private lemma rawMarginalizeCLM_mem_stateSector (s n : ℕ) (f : StateSector Ω μ (s + n)) :
    rawMarginalizeCLM μ s n f.1 ∈ stateSectorSubmodule Ω μ s := by
  rw [mem_stateSectorSubmodule]
  intro σ
  apply Lp.ext_iff.2
  have hcomp : (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv σ)
      (measurePreserving_permuteEnv μ σ) (rawMarginalizeCLM μ s n f.1) :
      Lp ℝ 1 (configMeasure μ s)) =ᵐ[configMeasure μ s]
      fun y ↦ (rawMarginalizeCLM μ s n f.1) (permuteEnv σ y) :=
    Lp.coeFn_compMeasurePreserving (rawMarginalizeCLM μ s n f.1)
      (measurePreserving_permuteEnv μ σ)
  have htoL1 : (rawMarginalizeCLM μ s n f.1 : Config Ω s → ℝ) =ᵐ[configMeasure μ s]
      fun y ↦ ∫ z : Fin n → Ω, f.1 (joinConfigEquiv s n (y, z))
        ∂(Measure.pi fun _ : Fin n ↦ μ) :=
    coeFn_rawMarginalizeFun μ s n f.1
  have htoL1_perm : (fun y ↦ (rawMarginalizeCLM μ s n f.1) (permuteEnv σ y))
      =ᵐ[configMeasure μ s]
      fun y ↦ ∫ z : Fin n → Ω, f.1 (joinConfigEquiv s n (permuteEnv σ y, z))
        ∂(Measure.pi fun _ : Fin n ↦ μ) :=
    (measurePreserving_permuteEnv μ σ).quasiMeasurePreserving.ae_eq_comp htoL1
  have hf_perm : (fun p : Config Ω s × (Fin n → Ω) ↦
      f.1 (permuteEnv (extendPermTail σ) (joinConfigEquiv s n p)))
      =ᵐ[(configMeasure μ s).prod (Measure.pi fun _ : Fin n ↦ μ)]
      fun p ↦ f.1 (joinConfigEquiv s n p) :=
    (measurePreserving_joinConfigEquiv μ s n).quasiMeasurePreserving.ae_eq_comp
      (StateSector.coeFn_permuteEnv_ae f (extendPermTail σ))
  filter_upwards [hcomp, htoL1_perm, htoL1, Measure.ae_ae_of_ae_prod hf_perm] with
    y hycomp hyperm hy hprod
  rw [hycomp, hyperm, hy]
  refine integral_congr_ae (hprod.mono fun z hz ↦ ?_)
  dsimp only
  rwa [joinConfigEquiv_permuteEnv]

/-- Contractive continuous linear operator integrating out the trailing `n` environment coordinates
of a state `f ∈ L^1_{1+s+n}` (`main.tex:386-390`). -/
def marginalizeEnvTail (s n : ℕ) : StateSector Ω μ (s + n) →L[ℝ] StateSector Ω μ s :=
  ((rawMarginalizeCLM μ s n).comp
    (stateSectorSubmodule Ω μ (s + n)).subtypeL).codRestrict
    (stateSectorSubmodule Ω μ s) (rawMarginalizeCLM_mem_stateSector μ s n)

/-- Almost-everywhere evaluation of `marginalizeEnvTail` as the Bochner integral over the trailing
`n` environment coordinates. -/
theorem coeFn_marginalizeEnvTail {s n : ℕ} (f : StateSector Ω μ (s + n)) :
    (marginalizeEnvTail μ s n f).1 =ᵐ[configMeasure μ s]
      fun y : Config Ω s ↦
        ∫ z : Fin n → Ω, f.1 (y.1, Fin.addCases y.2 z) ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  have hcoe : (marginalizeEnvTail μ s n f).1 = rawMarginalizeFun μ s n f.1 := by
    unfold marginalizeEnvTail rawMarginalizeCLM
    rfl
  rw [hcoe]
  filter_upwards [coeFn_rawMarginalizeFun μ s n f.1] with y hy
  simpa [joinConfigEquiv_apply] using hy

/-- Pointwise norm contraction `‖marginalizeEnvTail μ s n f‖ ≤ ‖f‖`. -/
theorem norm_marginalizeEnvTail_apply_le {s n : ℕ} (f : StateSector Ω μ (s + n)) :
    ‖marginalizeEnvTail μ s n f‖ ≤ ‖f‖ := by
  have hcoe : ‖marginalizeEnvTail μ s n f‖ = ‖rawMarginalizeFun μ s n f.1‖ := by
    change ‖(marginalizeEnvTail μ s n f).1‖ = _
    unfold marginalizeEnvTail rawMarginalizeCLM
    rfl
  have hf : ‖f‖ = ‖f.1‖ := rfl
  rw [hcoe, hf]
  simpa only [one_mul] using norm_rawMarginalizeFun_le μ s n f.1

/-- Operator norm bound `‖marginalizeEnvTail μ s n‖ ≤ 1`. -/
theorem norm_marginalizeEnvTail_le (s n : ℕ) :
    ‖marginalizeEnvTail μ s n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    exact norm_marginalizeEnvTail_apply_le μ f

/-- Fubini identity pairing an observable `b ∈ C_{1+s}` on the first `s` environment coordinates
with `f ∈ L^1_{1+s+n}`. -/
theorem sectorPairing_marginalizeEnvTail_castAdd {s n : ℕ}
    (b : ObservableSector Ω s) (f : StateSector Ω μ (s + n)) :
    (∫ x : Config Ω (s + n),
        b.1 (x.1, fun i ↦ x.2 (Fin.castAdd n i)) * f.1 x ∂(configMeasure μ (s + n))) =
      sectorPairing μ b (marginalizeEnvTail μ s n f) := by
  have hm : Measurable (fun x : Config Ω (s + n) ↦ (x.1, fun i : Fin s ↦ x.2 (Fin.castAdd n i))) :=
    measurable_fst.prodMk
      (Measurable.of_eval fun i ↦ (measurable_pi_apply (Fin.castAdd n i)).comp measurable_snd)
  have hInt_sn := integrable_bounded_comp_mul_l1 b.1 hm f.1
  have hInt_prod : Integrable
      (fun p : Config Ω s × (Fin n → Ω) ↦ b.1 p.1 * f.1 (joinConfigEquiv s n p))
      ((configMeasure μ s).prod (Measure.pi fun _ : Fin n ↦ μ)) := by
    have hcomp := ((measurePreserving_joinConfigEquiv μ s n).integrable_comp_emb
      (joinConfigEquiv (Ω := Ω) s n).measurableEmbedding).2 hInt_sn
    simpa only [Function.comp_def, joinConfigEquiv_castAdd] using hcomp
  have hpull := (measurePreserving_joinConfigEquiv μ s n).integral_comp
    (joinConfigEquiv (Ω := Ω) s n).measurableEmbedding
    (fun x : Config Ω (s + n) ↦ b.1 (x.1, fun i ↦ x.2 (Fin.castAdd n i)) * f.1 x)
  rw [← hpull]
  simp_rw [joinConfigEquiv_castAdd]
  rw [integral_prod _ hInt_prod, sectorPairing_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_marginalizeEnvTail μ f] with y hy
  rw [integral_const_mul, hy]
  simp [joinConfigEquiv_apply]

/-- Fubini-symmetry pairing identity along any injective selection `e : Fin s ↪ Fin (s + n)` of
environment variables. -/
theorem sectorPairing_emb_marginalizeEnvTail {s n : ℕ}
    (b : ObservableSector Ω s) (f : StateSector Ω μ (s + n)) (e : Fin s ↪ Fin (s + n)) :
    (∫ x : Config Ω (s + n),
        b.1 (x.1, fun i ↦ x.2 (e i)) * f.1 x ∂(configMeasure μ (s + n))) =
      sectorPairing μ b (marginalizeEnvTail μ s n f) := by
  let K₀ : Finset (Fin (s + n)) := Finset.univ.map (Fin.castAddEmb n)
  let K₁ : Finset (Fin (s + n)) := Finset.univ.map e
  let u₀ : Fin s → ↥K₀ :=
    fun i ↦ ⟨Fin.castAdd n i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have hu₀ : Function.Bijective u₀ :=
    (Fintype.bijective_iff_injective_and_card u₀).2
      ⟨fun i j h ↦ (Fin.castAddEmb n).injective (Subtype.ext_iff.mp h), by
        rw [Fintype.card_fin, Fintype.card_coe]
        simp [K₀]⟩
  let u₁ : Fin s → ↥K₁ :=
    fun i ↦ ⟨e i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have hu₁ : Function.Bijective u₁ :=
    (Fintype.bijective_iff_injective_and_card u₁).2
      ⟨fun i j h ↦ e.injective (Subtype.ext_iff.mp h), by
        rw [Fintype.card_fin, Fintype.card_coe]
        simp [K₁]⟩
  let eIn : {x : Fin (s + n) // x ∈ (K₀ : Set (Fin (s + n)))} ≃
      {x : Fin (s + n) // x ∈ (K₁ : Set (Fin (s + n)))} :=
    (Equiv.ofBijective u₀ hu₀).symm.trans (Equiv.ofBijective u₁ hu₁)
  have hcard_compl :
      Fintype.card {x : Fin (s + n) // x ∉ (K₀ : Set (Fin (s + n)))} =
        Fintype.card {x : Fin (s + n) // x ∉ (K₁ : Set (Fin (s + n)))} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    have h0 : Fintype.card {x : Fin (s + n) // x ∈ (K₀ : Set (Fin (s + n)))} = s :=
      (Fintype.card_of_bijective hu₀).symm.trans (Fintype.card_fin s)
    have h1 : Fintype.card {x : Fin (s + n) // x ∈ (K₁ : Set (Fin (s + n)))} = s :=
      (Fintype.card_of_bijective hu₁).symm.trans (Fintype.card_fin s)
    rw [h0, h1]
  let eOut := Fintype.equivOfCardEq hcard_compl
  let σ : Equiv.Perm (Fin (s + n)) :=
    (Equiv.Set.sumCompl (K₀ : Set (Fin (s + n)))).symm.trans
      ((Equiv.sumCongr eIn eOut).trans (Equiv.Set.sumCompl (K₁ : Set (Fin (s + n)))))
  have hσ : ∀ i : Fin s, σ (Fin.castAdd n i) = e i := by
    intro i
    have hmem : Fin.castAdd n i ∈ (K₀ : Set (Fin (s + n))) :=
      Finset.mem_coe.2 (Finset.mem_map_of_mem _ (Finset.mem_univ i))
    have h1 : (Equiv.Set.sumCompl (K₀ : Set (Fin (s + n)))).symm (Fin.castAdd n i) =
        Sum.inl (u₀ i) := Equiv.Set.sumCompl_symm_apply_of_mem hmem
    have h2 : eIn (u₀ i) = u₁ i := by
      simp [eIn]
    change (Equiv.Set.sumCompl (K₁ : Set (Fin (s + n))))
      ((Equiv.sumCongr eIn eOut)
        ((Equiv.Set.sumCompl (K₀ : Set (Fin (s + n)))).symm (Fin.castAdd n i))) = e i
    rw [h1, Equiv.sumCongr_apply, Sum.map_inl, h2]
    rfl
  have hpull := (measurePreserving_permuteEnv μ σ.symm).integral_comp
    (permuteEnvMeasurableEquiv (Ω := Ω) σ.symm).measurableEmbedding
    (fun x : Config Ω (s + n) ↦ b.1 (x.1, fun i ↦ x.2 (e i)) * f.1 x)
  rw [← hpull]
  have hae : (fun y : Config Ω (s + n) ↦
      b.1 ((permuteEnv σ.symm y).1, fun i ↦ (permuteEnv σ.symm y).2 (e i)) *
        f.1 (permuteEnv σ.symm y)) =ᵐ[configMeasure μ (s + n)]
      fun y ↦ b.1 (y.1, fun i ↦ y.2 (Fin.castAdd n i)) * f.1 y := by
    filter_upwards [StateSector.coeFn_permuteEnv_ae f σ.symm] with y hy
    rw [hy, permuteEnv_apply]
    have hcoord : (fun i : Fin s ↦ y.2 (σ.symm (e i))) = fun i ↦ y.2 (Fin.castAdd n i) := by
      ext i
      rw [← hσ i, σ.symm_apply_apply]
    rw [hcoord]
  change (∫ y : Config Ω (s + n),
      b.1 ((permuteEnv σ.symm y).1, fun i ↦ (permuteEnv σ.symm y).2 (e i)) *
        f.1 (permuteEnv σ.symm y) ∂(configMeasure μ (s + n))) = _
  rw [integral_congr_ae hae]
  exact sectorPairing_marginalizeEnvTail_castAdd μ b f

/-- Fubini-symmetry pairing identity for any subset `K : Finset (Fin (s + n))` of size `#K = s`. -/
theorem sectorPairing_marginalizeEnvTail {s n : ℕ}
    (b : ObservableSector Ω s) (f : StateSector Ω μ (s + n))
    (K : Finset (Fin (s + n))) (hK : #K = s) :
    (∫ x : Config Ω (s + n),
        b.1 (hK ▸ restrictEnv K x) * f.1 x ∂(configMeasure μ (s + n))) =
      sectorPairing μ b (marginalizeEnvTail μ s n f) := by
  let emb : Fin s ↪ Fin (s + n) :=
    (Fin.castOrderIso hK.symm).toEquiv.toEmbedding.trans (K.orderEmbOfFin rfl).toEmbedding
  have heq : ∀ x : Config Ω (s + n),
      (hK ▸ restrictEnv K x : Config Ω s) = (x.1, fun i ↦ x.2 (emb i)) := fun x ↦ by
    rw [eq_rec_config hK (restrictEnv K x)]
    rfl
  simp_rw [heq]
  exact sectorPairing_emb_marginalizeEnvTail μ b f emb

/-- Transport of `StateSector Ω μ m₁` along an equality `m₁ = m₂`. -/
def castStateSector {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : StateSector Ω μ m₁) :
    StateSector Ω μ m₂ :=
  h ▸ f

/-- Unfolding identity for `castStateSector`. -/
theorem castStateSector_def {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : StateSector Ω μ m₁) :
    castStateSector μ h f = h ▸ f := by
  unfold castStateSector
  rfl

private lemma obs_cast_eval {m₁ m₂ : ℕ} (h : m₁ = m₂) (b : ObservableSector Ω m₁)
    (y : Config Ω m₁) :
    b.1 y = (h ▸ b : ObservableSector Ω m₂).1 (h ▸ y) := by
  subst h
  rfl

private lemma sectorPairing_marginalizeEnvTail_of_add {s n m : ℕ} (hm : s + n = m)
    (K : Finset (Fin m)) (hK : #K = s) (b : ObservableSector Ω #K) (f : StateSector Ω μ m) :
    (∫ x : Config Ω m, b.1 (restrictEnv K x) * f.1 x ∂(configMeasure μ m)) =
      sectorPairing μ (hK ▸ b)
        (marginalizeEnvTail μ s n (castStateSector μ hm.symm f)) := by
  subst hm
  simp_rw [obs_cast_eval hK b]
  rw [castStateSector_def]
  exact sectorPairing_marginalizeEnvTail μ (hK ▸ b) f K hK

/-- Subset-restriction pairing identity on `Config Ω m` for any `K : Finset (Fin m)` without
cardinality casts on the observable `b : ObservableSector Ω #K`. -/
theorem sectorPairing_restrictEnv_marginalizeEnvTail {m : ℕ}
    (K : Finset (Fin m)) (b : ObservableSector Ω #K) (f : StateSector Ω μ m)
    (hm : #K + (m - #K) = m :=
      Nat.add_sub_of_le (K.card_le_univ.trans_eq (Fintype.card_fin m))) :
    (∫ x : Config Ω m, b.1 (restrictEnv K x) * f.1 x ∂(configMeasure μ m)) =
      sectorPairing μ b
        (marginalizeEnvTail μ #K (m - #K) (castStateSector μ hm.symm f)) :=
  sectorPairing_marginalizeEnvTail_of_add μ hm K rfl b f

private lemma tsum_pow_div_factorial_eq_exp (x : ℝ) :
    (∑' n : ℕ, x ^ n / (n ! : ℝ)) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma alpha_pow_mul_inv_factorial_norm {α : ℝ} {hα : 1 < α} (D : StateSeq Ω μ α hα)
    (s n : ℕ) :
    α ^ s * ((1 / (n ! : ℝ)) * ‖D.term (s + n)‖) =
      ((α⁻¹) ^ n / (n ! : ℝ)) * (α ^ (s + n) * ‖D.term (s + n)‖) := by
  have hα_ne : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hfact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [pow_add, inv_pow]
  field_simp [hα_ne, hfact]

private lemma finset_sum_shift_norm_le {α : ℝ} {hα : 1 < α} (D : StateSeq Ω μ α hα)
    (S : Finset ℕ) (n : ℕ) :
    (∑ s ∈ S, α ^ (s + n) * ‖D.term (s + n)‖) ≤ D.norm := by
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  rw [StateSeq.norm_def]
  have hmap : (∑ s ∈ S, α ^ (s + n) * ‖D.term (s + n)‖) =
      ∑ m ∈ S.map (addRightEmbedding n), α ^ m * ‖D.term m‖ :=
    (Finset.sum_map S (addRightEmbedding n) (fun m ↦ α ^ m * ‖D.term m‖)).symm
  rw [hmap]
  exact D.summable.sum_le_tsum _ fun m _ ↦ by positivity

private lemma integrable_sum_finset {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    (S : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ S, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ S, f i x) ν := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ha_int : Integrable (f a) ν := hf a (Finset.mem_insert_self a S)
    have hS_int : Integrable (fun x ↦ ∑ i ∈ S, f i x) ν :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ha_int.add hS_int

private lemma integral_sum_finset {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    (S : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ S, Integrable (f i) ν) :
    (∫ x, (∑ i ∈ S, f i x) ∂ν) = ∑ i ∈ S, ∫ x, f i x ∂ν := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ha_int : Integrable (f a) ν := hf a (Finset.mem_insert_self a S)
    have hS_int : Integrable (fun x ↦ ∑ i ∈ S, f i x) ν :=
      integrable_sum_finset S fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hS_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma cast_stateTerm_eq {α : ℝ} {hα : 1 < α} (D : StateSeq Ω μ α hα) {m₁ m₂ : ℕ}
    (h : m₁ = m₂) :
    castStateSector μ h (D.term m₁) = D.term m₂ := by
  subst h
  rfl

private lemma summable_norm_marginalizeEnvTail_terms {α : ℝ} {hα : 1 < α}
    (D : StateSeq Ω μ α hα) (s : ℕ) :
    Summable fun n : ℕ ↦
      ‖(1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n))‖ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hmajor : Summable fun n : ℕ ↦ (α ^ s)⁻¹ * (((α⁻¹) ^ n / (n ! : ℝ)) * D.norm) :=
    ((Real.summable_pow_div_factorial α⁻¹).mul_right D.norm).mul_left (α ^ s)⁻¹
  refine Summable.of_nonneg_of_le (fun _ ↦ _root_.norm_nonneg _) (fun n ↦ ?_) hmajor
  have hfact_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hterm_le_norm : α ^ (s + n) * ‖D.term (s + n)‖ ≤ D.norm := by
    simpa using finset_sum_shift_norm_le μ D {s} n
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hfact_pos)]
  calc (1 / (n ! : ℝ)) * ‖marginalizeEnvTail μ s n (D.term (s + n))‖
      ≤ (1 / (n ! : ℝ)) * ‖D.term (s + n)‖ :=
        mul_le_mul_of_nonneg_left (norm_marginalizeEnvTail_apply_le μ _)
          (one_div_nonneg.mpr hfact_pos.le)
    _ = (α ^ s)⁻¹ * (α ^ s * ((1 / (n ! : ℝ)) * ‖D.term (s + n)‖)) := by
        have hαs : α ^ s ≠ 0 := pow_ne_zero s hα0.ne'
        field_simp [hαs]
    _ = (α ^ s)⁻¹ * (((α⁻¹) ^ n / (n ! : ℝ)) * (α ^ (s + n) * ‖D.term (s + n)‖)) := by
        rw [alpha_pow_mul_inv_factorial_norm μ D s n]
    _ ≤ (α ^ s)⁻¹ * (((α⁻¹) ^ n / (n ! : ℝ)) * D.norm) := by
        gcongr

/-- Summability in `StateSector Ω μ s` of the environment-marginalization series
`∑_{n=0}^∞ (1 / n!) ∫ D_{1+s+n} du_{s+1} … du_{s+n}` for `D ∈ L^1_α` (`1 < α`,
`main.tex:386-390`). -/
theorem summable_marginalizeEnvTail_terms {α : ℝ} {hα : 1 < α} (D : StateSeq Ω μ α hα) (s : ℕ) :
    Summable fun n : ℕ ↦
      (1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n)) := by
  have _ : CompleteSpace (StateSector Ω μ s) := instCompleteSpaceStateSector Ω μ s
  exact (summable_norm_marginalizeEnvTail_terms μ D s).of_norm

private lemma sum_weighted_marginal_tsum_le {α : ℝ} {hα : 1 < α} (D : StateSeq Ω μ α hα)
    (S : Finset ℕ) :
    (∑ s ∈ S, α ^ s * ‖∑' n : ℕ,
        (1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n))‖) ≤
      Real.exp α⁻¹ * D.norm := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hrow_summable : ∀ s : ℕ, Summable fun n : ℕ ↦
      ((α⁻¹) ^ n / (n ! : ℝ)) * (α ^ (s + n) * ‖D.term (s + n)‖) := fun s ↦ by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial α⁻¹).mul_right D.norm)
    have hle : α ^ (s + n) * ‖D.term (s + n)‖ ≤ D.norm := by
      simpa using finset_sum_shift_norm_le μ D {s} n
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hpointwise : ∀ s : ℕ,
      α ^ s * ‖∑' n : ℕ, (1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n))‖ ≤
        ∑' n : ℕ, ((α⁻¹) ^ n / (n ! : ℝ)) * (α ^ (s + n) * ‖D.term (s + n)‖) := by
    intro s
    have hnorm_sum := summable_norm_marginalizeEnvTail_terms μ D s
    calc α ^ s * ‖∑' n : ℕ, (1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n))‖
        ≤ α ^ s * ∑' n : ℕ,
            ‖(1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n))‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm_sum) (pow_nonneg hα0.le s)
      _ = ∑' n : ℕ, α ^ s *
            ‖(1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n))‖ := by
          rw [tsum_mul_left]
      _ ≤ ∑' n : ℕ, ((α⁻¹) ^ n / (n ! : ℝ)) * (α ^ (s + n) * ‖D.term (s + n)‖) := by
          refine (hnorm_sum.mul_left (α ^ s)).tsum_le_tsum (fun n ↦ ?_) (hrow_summable s)
          have hfact_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hfact_pos),
            ← alpha_pow_mul_inv_factorial_norm μ D s n]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_marginalizeEnvTail_apply_le μ _)
              (one_div_nonneg.mpr hfact_pos.le))
            (pow_nonneg hα0.le s)
  calc (∑ s ∈ S, α ^ s * ‖∑' n : ℕ,
          (1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n))‖)
      ≤ ∑ s ∈ S, ∑' n : ℕ, ((α⁻¹) ^ n / (n ! : ℝ)) * (α ^ (s + n) * ‖D.term (s + n)‖) :=
        Finset.sum_le_sum fun s _ ↦ hpointwise s
    _ = ∑' n : ℕ, ∑ s ∈ S, ((α⁻¹) ^ n / (n ! : ℝ)) * (α ^ (s + n) * ‖D.term (s + n)‖) :=
        (Summable.tsum_finsetSum fun s _ ↦ hrow_summable s).symm
    _ ≤ ∑' n : ℕ, ((α⁻¹) ^ n / (n ! : ℝ)) * D.norm := by
        refine (summable_sum fun s _ ↦ hrow_summable s).tsum_le_tsum (fun n ↦ ?_)
          ((Real.summable_pow_div_factorial α⁻¹).mul_right D.norm)
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (finset_sum_shift_norm_le μ D S n) (by positivity)
    _ = Real.exp α⁻¹ * D.norm := by
        rw [tsum_mul_right, tsum_pow_div_factorial_eq_exp]

/-- Sequence `F = (F_{1+s})_{s ≥ 0} ∈ L^1_α` of reduced distribution functions associated with an
unreduced grand-canonical state `D ∈ L^1_α` with nonzero normalizing factor `(I, D) ≠ 0`
(`main.tex:386-390`). -/
def toReducedState {α : ℝ} {hα : 1 < α} (D : StateSeq Ω μ α hα)
    (_hD : grandNormFactor μ D ≠ 0) : StateSeq Ω μ α hα where
  term s := (grandNormFactor μ D)⁻¹ •
    ∑' n : ℕ, (1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n))
  summable := by
    have hα0 : 0 < α := zero_lt_one.trans hα
    have hunnorm : Summable fun s : ℕ ↦
        α ^ s * ‖∑' n : ℕ, (1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n))‖ :=
      summable_of_sum_le (fun s ↦ by positivity) (sum_weighted_marginal_tsum_le μ D)
    have heq : (fun s : ℕ ↦ α ^ s * ‖(grandNormFactor μ D)⁻¹ •
        ∑' n : ℕ, (1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n))‖) =
        fun s : ℕ ↦ |(grandNormFactor μ D)⁻¹| *
          (α ^ s * ‖∑' n : ℕ,
            (1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n))‖) := by
      ext s
      rw [norm_smul, Real.norm_eq_abs]
      ring
    rw [heq]
    exact hunnorm.mul_left _

/-- Unfolding identity for `toReducedState`. -/
theorem toReducedState_def {α : ℝ} {hα : 1 < α} (D : StateSeq Ω μ α hα)
    (hD : grandNormFactor μ D ≠ 0) :
    (toReducedState μ D hD).term = fun s ↦ (grandNormFactor μ D)⁻¹ •
      ∑' n : ℕ, (1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n)) := by
  unfold toReducedState
  rfl

@[simp] theorem toReducedState_term {α : ℝ} {hα : 1 < α} (D : StateSeq Ω μ α hα)
    (hD : grandNormFactor μ D ≠ 0) (s : ℕ) :
    (toReducedState μ D hD).term s = (grandNormFactor μ D)⁻¹ •
      ∑' n : ℕ, (1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n)) := by
  unfold toReducedState
  rfl

/-- Norm estimate `‖toReducedState μ D hD‖_{L^1_α} ≤ |(I, D)⁻¹| * exp(α⁻¹) * ‖D‖_{L^1_α}`. -/
theorem norm_toReducedState_le {α : ℝ} {hα : 1 < α} (D : StateSeq Ω μ α hα)
    (hD : grandNormFactor μ D ≠ 0) :
    (toReducedState μ D hD).norm ≤
      |(grandNormFactor μ D)⁻¹| * Real.exp α⁻¹ * D.norm := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [StateSeq.norm_def]
  have heq : (fun s : ℕ ↦ α ^ s * ‖(toReducedState μ D hD).term s‖) =
      fun s : ℕ ↦ |(grandNormFactor μ D)⁻¹| *
        (α ^ s * ‖∑' n : ℕ,
          (1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n))‖) := by
    ext s
    rw [toReducedState_term, norm_smul, Real.norm_eq_abs]
    ring
  rw [heq, tsum_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Real.tsum_le_of_sum_le (fun s ↦ by positivity) (sum_weighted_marginal_tsum_le μ D))
    (abs_nonneg _)

/-! ### Mean-value duality -/

private def sectorPairingRightCLM {s : ℕ} (b : ObservableSector Ω s) :
    StateSector Ω μ s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ sectorPairing μ b f
      map_add' := fun f₁ f₂ ↦ sectorPairing_add_right μ b f₁ f₂
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply, sectorPairing_smul_right, smul_eq_mul] }
    ‖b‖ fun f ↦ by
      rw [Real.norm_eq_abs]
      exact abs_sectorPairing_le μ b f

private def antidiagSigmaEquiv : (Σ m : ℕ, ↥(Finset.antidiagonal m)) ≃ ℕ × ℕ where
  toFun x := x.2.1
  invFun p := ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.2 rfl⟩⟩
  left_inv := by
    rintro ⟨m, ⟨p, hp⟩⟩
    have hm : p.1 + p.2 = m := Finset.mem_antidiagonal.1 hp
    subst hm
    rfl
  right_inv _ := rfl

/-- Unnormalized series duality between `(O, D)` and the double series of reduced observables
against marginalized environment tails. -/
theorem seqPairing_eq_reduced_tsum {γ α : ℝ} {hγ : 0 < γ} {hα : 1 < α} (hγα : γ⁻¹ ≤ α)
    (O : ObservableSeq Ω γ hγ) (D : StateSeq Ω μ α hα) :
    seqPairing μ hγα O D =
      ∑' s : ℕ, (1 / (s ! : ℝ)) *
        sectorPairing μ ((toReducedObservable O).term s)
          (∑' n : ℕ, (1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n))) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  let B := toReducedObservable O
  have hB0 : 0 ≤ B.norm := B.norm_nonneg
  let a : ℕ × ℕ → ℝ := fun p ↦
    (1 / (p.1 ! : ℝ)) * ((1 / (p.2 ! : ℝ)) *
      sectorPairing μ (B.term p.1) (marginalizeEnvTail μ p.1 p.2 (D.term (p.1 + p.2))))
  have ha_bound : ∀ p : ℕ × ℕ,
      ‖a p‖ ≤
        B.norm * (((α⁻¹) ^ p.2 / (p.2 ! : ℝ)) * (α ^ (p.1 + p.2) * ‖D.term (p.1 + p.2)‖)) := by
    rintro ⟨s, n⟩
    have hs_fact : (0 : ℝ) < (s ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
    have hn_fact : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hγs : 0 < γ ^ s := pow_pos hγ s
    have hpow_le : (γ⁻¹) ^ s ≤ α ^ s := pow_le_pow_left₀ (inv_nonneg.2 hγ.le) hγα s
    have hb_le : (1 / (s ! : ℝ)) * ‖B.term s‖ ≤ B.norm * α ^ s := by
      calc (1 / (s ! : ℝ)) * ‖B.term s‖
          = ((γ ^ s / (s ! : ℝ)) * ‖B.term s‖) * (γ⁻¹) ^ s := by
            rw [inv_pow]
            field_simp [hγs.ne', hs_fact.ne']
        _ ≤ B.norm * α ^ s :=
            mul_le_mul (B.weight_mul_term_norm_le s) hpow_le
              (pow_nonneg (inv_nonneg.2 hγ.le) s) hB0
    rw [Real.norm_eq_abs]
    dsimp only [a]
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hs_fact), abs_of_pos (one_div_pos.2 hn_fact)]
    calc (1 / (s ! : ℝ)) * ((1 / (n ! : ℝ)) *
            |sectorPairing μ (B.term s) (marginalizeEnvTail μ s n (D.term (s + n)))|)
        ≤ (1 / (s ! : ℝ)) * ((1 / (n ! : ℝ)) * (‖B.term s‖ * ‖D.term (s + n)‖)) := by
          gcongr
          exact (abs_sectorPairing_le μ _ _).trans
            (mul_le_mul_of_nonneg_left (norm_marginalizeEnvTail_apply_le μ _)
              (_root_.norm_nonneg _))
      _ = ((1 / (s ! : ℝ)) * ‖B.term s‖) * ((1 / (n ! : ℝ)) * ‖D.term (s + n)‖) := by ring
      _ ≤ (B.norm * α ^ s) * ((1 / (n ! : ℝ)) * ‖D.term (s + n)‖) :=
          mul_le_mul_of_nonneg_right hb_le (by positivity)
      _ = B.norm * (α ^ s * ((1 / (n ! : ℝ)) * ‖D.term (s + n)‖)) := by ring
      _ = B.norm * (((α⁻¹) ^ n / (n ! : ℝ)) * (α ^ (s + n) * ‖D.term (s + n)‖)) := by
          rw [alpha_pow_mul_inv_factorial_norm μ D s n]
  have ha_summable : Summable a := by
    refine (summable_of_sum_le (c := B.norm * (Real.exp α⁻¹ * D.norm))
      (fun p ↦ _root_.norm_nonneg (a p)) fun P ↦ ?_).of_norm
    let S := P.image Prod.fst
    let N := P.image Prod.snd
    have hsub : P ⊆ S ×ˢ N := fun p hp ↦
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    calc ∑ p ∈ P, ‖a p‖
        ≤ ∑ p ∈ P, B.norm *
            (((α⁻¹) ^ p.2 / (p.2 ! : ℝ)) * (α ^ (p.1 + p.2) * ‖D.term (p.1 + p.2)‖)) :=
          Finset.sum_le_sum fun p _ ↦ ha_bound p
      _ ≤ ∑ p ∈ S ×ˢ N, B.norm *
            (((α⁻¹) ^ p.2 / (p.2 ! : ℝ)) * (α ^ (p.1 + p.2) * ‖D.term (p.1 + p.2)‖)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = B.norm * ∑ n ∈ N, ((α⁻¹) ^ n / (n ! : ℝ)) *
            (∑ s ∈ S, α ^ (s + n) * ‖D.term (s + n)‖) := by
          rw [Finset.sum_product_right]
          dsimp only
          simp_rw [← Finset.mul_sum]
      _ ≤ B.norm * ∑ n ∈ N, ((α⁻¹) ^ n / (n ! : ℝ)) * D.norm := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) hB0
          exact mul_le_mul_of_nonneg_left (finset_sum_shift_norm_le μ D S n) (by positivity)
      _ ≤ B.norm * (Real.exp α⁻¹ * D.norm) := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ?_ D.norm_nonneg) hB0
          rw [← tsum_pow_div_factorial_eq_exp]
          exact (Real.summable_pow_div_factorial α⁻¹).sum_le_tsum N fun n _ ↦ by positivity
  have hrhs : (∑' p : ℕ × ℕ, a p) =
      ∑' s : ℕ, (1 / (s ! : ℝ)) *
        sectorPairing μ (B.term s)
          (∑' n : ℕ, (1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n))) := by
    rw [ha_summable.tsum_prod]
    refine tsum_congr fun s ↦ ?_
    dsimp only [a]
    rw [tsum_mul_left]
    congr 1
    have hmap := (sectorPairingRightCLM μ (B.term s)).map_tsum
      (summable_marginalizeEnvTail_terms μ D s)
    simpa [sectorPairingRightCLM, sectorPairing_smul_right] using hmap.symm
  have hlhs : (∑' p : ℕ × ℕ, a p) = seqPairing μ hγα O D := by
    have hsig : Summable (fun c ↦ a (antidiagSigmaEquiv c)) :=
      antidiagSigmaEquiv.summable_iff.2 ha_summable
    rw [← antidiagSigmaEquiv.tsum_eq a, hsig.tsum_sigma]
    rw [seqPairing_def]
    refine tsum_congr fun m ↦ ?_
    rw [tsum_fintype]
    have hattach : (∑ q : ↥(Finset.antidiagonal m), a (antidiagSigmaEquiv ⟨m, q⟩)) =
        ∑ p ∈ Finset.antidiagonal m, a p := by
      change (∑ q ∈ (Finset.antidiagonal m).attach, a q.1) = _
      exact Finset.sum_attach (Finset.antidiagonal m) a
    rw [hattach, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun s n ↦ a (s, n))]
    have hanti : ∀ s ∈ Finset.range (m + 1),
        a (s, m - s) = (1 / (m ! : ℝ)) *
          ∑ K ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
            ∫ x : Config Ω m, (B.term #K).1 (restrictEnv K x) * (D.term m).1 x
              ∂(configMeasure μ m) := by
      intro s hs_mem
      have hs : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_mem)
      have hm_eq : s + (m - s) = m := Nat.add_sub_of_le hs
      have hchoose : (m.choose s : ℝ) * (s ! : ℝ) * ((m - s)! : ℝ) = (m ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hs
      have hchoose_ne : (m.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne'
      have hs_fact : (s ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      have hms_fact : ((m - s)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - s))
      have hm_fact : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hcoef : (1 / (s ! : ℝ)) * (1 / ((m - s)! : ℝ)) =
          (1 / (m ! : ℝ)) * (m.choose s : ℝ) := by
        rw [← hchoose]
        field_simp [hs_fact, hms_fact, hm_fact, hchoose_ne]
      have hconst_sum : (∑ K ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          ∫ x : Config Ω m, (B.term #K).1 (restrictEnv K x) * (D.term m).1 x
            ∂(configMeasure μ m)) =
          (m.choose s : ℝ) *
            sectorPairing μ (B.term s)
              (marginalizeEnvTail μ s (m - s) (D.term (s + (m - s)))) := by
        calc (∑ K ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
                ∫ x : Config Ω m, (B.term #K).1 (restrictEnv K x) * (D.term m).1 x
                  ∂(configMeasure μ m))
            = ∑ _K ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
                sectorPairing μ (B.term s)
                  (marginalizeEnvTail μ s (m - s) (D.term (s + (m - s)))) := by
              refine Finset.sum_congr rfl fun K hK ↦ ?_
              have hKcard : #K = s := (Finset.mem_powersetCard.mp hK).2
              rw [sectorPairing_marginalizeEnvTail_of_add μ hm_eq K hKcard
                (B.term #K) (D.term m)]
              have hb_eq : (hKcard ▸ B.term #K) = B.term s := by
                clear hm_eq hs hs_mem hchoose hchoose_ne hms_fact hcoef
                subst hKcard
                rfl
              have hd_eq : castStateSector μ hm_eq.symm (D.term m) = D.term (s + (m - s)) :=
                cast_stateTerm_eq μ D hm_eq.symm
              rw [hb_eq, hd_eq]
          _ = (m.choose s : ℝ) *
                sectorPairing μ (B.term s)
                  (marginalizeEnvTail μ s (m - s) (D.term (s + (m - s)))) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
      dsimp only [a]
      rw [hconst_sum, ← mul_assoc, hcoef, mul_assoc]
    rw [Finset.sum_congr rfl hanti, ← Finset.mul_sum]
    congr 1
    have hfib : (∑ s ∈ Finset.range (m + 1),
        ∑ K ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          ∫ x : Config Ω m, (B.term #K).1 (restrictEnv K x) * (D.term m).1 x
            ∂(configMeasure μ m)) =
        ∑ K : Finset (Fin m),
          ∫ x : Config Ω m, (B.term #K).1 (restrictEnv K x) * (D.term m).1 x
            ∂(configMeasure μ m) := by
      trans ∑ s ∈ Finset.range (m + 1),
          ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin m) ↦ #K = s),
            ∫ x : Config Ω m, (B.term #K).1 (restrictEnv K x) * (D.term m).1 x
              ∂(configMeasure μ m)
      · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext K
        simp [Finset.mem_powersetCard]
      · refine Finset.sum_fiberwise_of_maps_to (fun K _ ↦ ?_) _
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact K.card_le_univ.trans_eq (Fintype.card_fin m)
    rw [hfib]
    have hIntK : ∀ K : Finset (Fin m),
        Integrable (fun x : Config Ω m ↦ (B.term #K).1 (restrictEnv K x) * (D.term m).1 x)
          (configMeasure μ m) := by
      intro K
      refine ((L1.integrable_coeFn (D.term m).1).norm.const_mul ‖(B.term #K).1‖).mono'
        (((B.term #K).1.measurable.comp (measurable_restrictEnv K)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable (D.term m).1)) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      have hle : |(B.term #K).1 (restrictEnv K x)| ≤ ‖(B.term #K).1‖ := by
        simpa only [Real.norm_eq_abs] using
          BoundedBorelMap.norm_coe_le_norm (B.term #K).1 (restrictEnv K x)
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    rw [← integral_sum_finset Finset.univ fun K _ ↦ hIntK K]
    have hunred : (fun x : Config Ω m ↦
        ∑ K : Finset (Fin m), (B.term #K).1 (restrictEnv K x) * (D.term m).1 x) =
        fun x ↦ (O.term m).1 x * (D.term m).1 x := by
      ext x
      rw [← Finset.sum_mul, ← unreducedObsTerm_apply]
      have hO : unreducedObsTerm B.term m = O.term m := by
        change unreducedObsTerm (toReducedObservable O).term m = O.term m
        rw [toReducedObservable_def, unreducedObsTerm_reducedObsTerm]
      rw [hO]
    rw [hunred, ← sectorPairing_def]
  rw [← hlhs, hrhs]

/-- Mean-value duality identity `(I, D)⁻¹ (O, D) = (B, F)` (`\label{avmar}`, `main.tex:368-372`)
for `0 < γ`, `1 < α`, `γ⁻¹ ≤ α`, and `(I, D) ≠ 0`. -/
theorem meanValue_eq_reduced_seqPairing {γ α : ℝ} {hγ : 0 < γ} {hα : 1 < α} (hγα : γ⁻¹ ≤ α)
    (O : ObservableSeq Ω γ hγ) (D : StateSeq Ω μ α hα) (hD : grandNormFactor μ D ≠ 0) :
    meanValue μ hγα O D hD =
      seqPairing μ hγα (toReducedObservable O) (toReducedState μ D hD) := by
  rw [meanValue_def, seqPairing_eq_reduced_tsum μ hγα O D, seqPairing_def]
  have heq : (fun s : ℕ ↦
      (1 / (s ! : ℝ)) *
        sectorPairing μ ((toReducedObservable O).term s)
          ((toReducedState μ D hD).term s)) =
      fun s : ℕ ↦ (grandNormFactor μ D)⁻¹ *
        ((1 / (s ! : ℝ)) *
          sectorPairing μ ((toReducedObservable O).term s)
            (∑' n : ℕ, (1 / (n ! : ℝ)) • marginalizeEnvTail μ s n (D.term (s + n)))) := by
    ext s
    rw [toReducedState_term, sectorPairing_smul_right]
    ring
  rw [heq, tsum_mul_left]

/-- Specialization of `meanValue_eq_reduced_seqPairing` to the parameter regime `1 < α`,
`α⁻¹ < γ`, and `(I, D) ≠ 0` stated in `main.tex:356` and `main.tex:392-394`. -/
theorem meanValue_eq_reduced_seqPairing_of_one_lt {γ α : ℝ} {hα : 1 < α} (hγα : α⁻¹ < γ)
    (O : ObservableSeq Ω γ ((inv_pos.2 (zero_lt_one.trans hα)).trans hγα))
    (D : StateSeq Ω μ α hα) (hD : grandNormFactor μ D ≠ 0) :
    let hγ0 : 0 < γ := (inv_pos.2 (zero_lt_one.trans hα)).trans hγα
    let hle : γ⁻¹ ≤ α := (inv_le_comm₀ hγ0 (zero_lt_one.trans hα)).2 hγα.le
    meanValue μ hle O D hD =
      seqPairing μ hle (toReducedObservable O) (toReducedState μ D hD) := by
  intro hγ0 hle
  exact meanValue_eq_reduced_seqPairing μ hle O D hD

end MarginalizationAndDuality

end Papers.arxiv_2412_09137
