module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Lang, Clélia de Mulatier, Rick Quax,
   Patrick Forré, "Abstract Markov Random Fields", arXiv:2407.02134 (v3),
   https://arxiv.org/abs/2407.02134v3, DOI: https://doi.org/10.46298/compositionality-8-1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02134.HuTheorem
public import Papers.arxiv_2407_02134.RandomVariables
public import Papers.arxiv_2407_02134.Separoids

import Mathlib.Tactic.Ring

/-!
# Probabilistic Conditional Independence and Stability under Conditioning

Formalization of Sections 2.3 and 5.1 of Leon Lang, Clélia de Mulatier, Rick Quax, and
Patrick Forré, *Abstract Markov Random Fields* (`arXiv:2407.02134v3`,
DOI `10.46298/compositionality-8-1`).

## Main declarations

- `PIndepFun`, `PIndep`, `PIndepFun.symm`, `pIndepFun_congr`, `pIndepFun_iff_cond_mul`,
  `pIndepFun_iff_fiberCond_mul`, `pIndepFun_iff_fiberCond_eq`, `pIndep_ofFun_iff`,
  `pIndepFun_iff_condMutualInfoRVReal_eq_zero`, `pIndep_iff_condInteractionInfo_eq_zero`.
- `isSeparoid_pIndep`.
- `IsPCondMutIndep`, `IsPFCMI`, `IsPMRF`, `IsPMarkovChain`, `isPMRF_iff_hasCutsetProp`,
  `isPMarkovChain_iff_future_past`, `isPMarkovChain_iff_isPMRF`.
- `IsACPMF`, `IsACPMF.map`, `IsACPMF.fiberCond`, `isACPMF_iff_toMeasure`.
- `fiberCond_map_cond_eq`, `pIndepFun_fiberCond`, `PIndep.fiberCond`, `IsPFCMI.fiberCond`,
  `IsPMRF.fiberCond`, `IsPMarkovChain.fiberCond`.
- `IsEqualTransitions`, `isEqualTransitions_ofFun_iff`, `IsEqualTransitions.fiberCond`.

## Source correspondence

From `markov_random_fields.tex` (`arXiv:2407.02134v3`):
- `def:probabilistic_independence` (L528–552): `PIndepFun`, `PIndep`, `pIndepFun_congr`,
  `pIndepFun_iff_cond_mul`, `pIndepFun_iff_fiberCond_mul`, `pIndepFun_iff_fiberCond_eq`.
- `pro:forms_a_separoid` (L586–595): `isSeparoid_pIndep`.
- `eq:equivalence` (L632–634): `pIndepFun_iff_condMutualInfoRVReal_eq_zero`,
  `pIndep_iff_condInteractionInfo_eq_zero`.
- `def:global_markov_property`, `def:markov_chain`, `ter:probabilistic_terminology`
  (L600–684, L1952–1966): `IsPCondMutIndep`, `IsPFCMI`, `IsPMRF`, `IsPMarkovChain`.
- `def:absolutely_continuous` (L1938–1946): `IsACPMF`.
- `lem:double_conditioning` (L1971–1988): `fiberCond_map_cond_eq`.
- `lem:independence_propagates` (L1992–2024): `pIndepFun_fiberCond`, `PIndep.fiberCond`.
- `pro:fcmi_stable_conditioning` (L2027–2053): `IsPFCMI.fiberCond`.
- `cor:mrf_stable_conditioning` (L2056–2070): `IsPMRF.fiberCond`, `IsPMarkovChain.fiberCond`.
- `pro:conditionals_still_same_propagates` (L2086–2142): `IsEqualTransitions`,
  `IsEqualTransitions.fiberCond`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_02134

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section PMFHelpers

private lemma map_pair_le_left {Ω E₁ E₂ : Type*} (P : PMF Ω)
    (U : Ω → E₁) (V : Ω → E₂) (u : E₁) (v : E₂) :
    P.map (fun ω ↦ (U ω, V ω)) (u, v) ≤ P.map U u := by
  classical
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun ω ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (congrArg Prod.fst h1) h2
  · exact zero_le
  · exact le_rfl

private lemma map_pair_le_right {Ω E₁ E₂ : Type*} (P : PMF Ω)
    (U : Ω → E₁) (V : Ω → E₂) (u : E₁) (v : E₂) :
    P.map (fun ω ↦ (U ω, V ω)) (u, v) ≤ P.map V v := by
  classical
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun ω ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (congrArg Prod.snd h1) h2
  · exact zero_le
  · exact le_rfl

private lemma map_pair_eq_zero_left {Ω E₁ E₂ : Type*} {P : PMF Ω}
    {U : Ω → E₁} {V : Ω → E₂} {u : E₁} (hu : P.map U u = 0) (v : E₂) :
    P.map (fun ω ↦ (U ω, V ω)) (u, v) = 0 :=
  le_zero_iff.mp ((map_pair_le_left P U V u v).trans_eq hu)

private lemma map_pair_eq_zero_right {Ω E₁ E₂ : Type*} {P : PMF Ω}
    {U : Ω → E₁} {V : Ω → E₂} (u : E₁) {v : E₂} (hv : P.map V v = 0) :
    P.map (fun ω ↦ (U ω, V ω)) (u, v) = 0 :=
  le_zero_iff.mp ((map_pair_le_right P U V u v).trans_eq hv)

private lemma map_pair_ne_zero_left {Ω E₁ E₂ : Type*} {P : PMF Ω}
    {U : Ω → E₁} {V : Ω → E₂} {u : E₁} {v : E₂}
    (h : P.map (fun ω ↦ (U ω, V ω)) (u, v) ≠ 0) : P.map U u ≠ 0 :=
  fun hu ↦ h (map_pair_eq_zero_left hu v)

private lemma map_pair_ne_zero_right {Ω E₁ E₂ : Type*} {P : PMF Ω}
    {U : Ω → E₁} {V : Ω → E₂} {u : E₁} {v : E₂}
    (h : P.map (fun ω ↦ (U ω, V ω)) (u, v) ≠ 0) : P.map V v ≠ 0 :=
  fun hv ↦ h (map_pair_eq_zero_right u hv)

private lemma map_eq_zero_of_forall {Ω E : Type*} (P : PMF Ω) (f : Ω → E) {a : E}
    (h : ∀ ω, f ω = a → P ω = 0) : P.map f a = 0 := by
  classical
  rw [PMF.map_apply, tsum_eq_zero_iff]
  intro ω
  split_ifs with ha
  · exact h ω ha.symm
  · rfl

private lemma map_eq_zero_of_not_mem_range {Ω E : Type*} (P : PMF Ω) (f : Ω → E) {a : E}
    (h : ¬∃ ω, f ω = a) : P.map f a = 0 :=
  map_eq_zero_of_forall P f fun ω hω ↦ (h ⟨ω, hω⟩).elim

private lemma sum_map_pair_fst {Ω E₁ E₂ : Type*} [Fintype E₁] (P : PMF Ω)
    (U : Ω → E₁) (V : Ω → E₂) (v : E₂) :
    ∑ u : E₁, P.map (fun ω ↦ (U ω, V ω)) (u, v) = P.map V v := by
  classical
  have hcomp : P.map V = (P.map fun ω ↦ (U ω, V ω)).map Prod.snd := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, PMF.map_apply, tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [tsum_eq_single v]
  · simp
  · intro v' hv'; simp [Ne.symm hv']

private lemma map_eq_of_preimage_eq {Ω α β : Type*} (P : PMF Ω)
    {f : Ω → α} {g : Ω → β} {a : α} {b : β}
    (hiff : ∀ ω, f ω = a ↔ g ω = b) : P.map f a = P.map g b := by
  classical
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω ↦ ?_
  by_cases hf : f ω = a
  · simp [hf, (hiff ω).mp hf]
  · have hg : g ω ≠ b := fun h ↦ hf ((hiff ω).mpr h)
    simp [Ne.symm hf, Ne.symm hg]

private lemma fiberCond_eq_of_preimage_eq {Ω α β : Type*} (P : PMF Ω)
    {f : Ω → α} {g : Ω → β} {a : α} {b : β}
    (hiff : ∀ ω, f ω = a ↔ g ω = b) (ha : P.map f a ≠ 0) (hb : P.map g b ≠ 0) :
    P.fiberCond f a ha = P.fiberCond g b hb := by
  have hpre : f ⁻¹' {a} = g ⁻¹' {b} := Set.ext hiff
  have hmap : P.map f a = P.map g b := map_eq_of_preimage_eq P hiff
  ext ω
  rw [PMF.fiberCond_apply, PMF.fiberCond_apply, hpre, hmap]

private lemma fiberCond_map_mul_pair {Ω E₁ E₂ : Type*} (P : PMF Ω)
    (Y : Ω → E₁) (X : Ω → E₂) (y : E₁) (hy : P.map Y y ≠ 0) (x : E₂) :
    (P.fiberCond Y y hy).map X x * P.map Y y = P.map (fun ω ↦ (X ω, Y ω)) (x, y) := by
  rw [fiberCond_map_apply P Y X y hy x,
    map_eq_of_preimage_eq P (g := fun ω ↦ (X ω, Y ω)) (a := (y, x)) (b := (x, y))
      (fun ω ↦ by simp only [Prod.ext_iff, and_comm]),
    ENNReal.div_mul_cancel hy ((P.map Y).apply_ne_top y)]

private lemma map_eq_of_factors {Ω α β : Type*} {P₁ P₂ : PMF Ω}
    {g : Ω → α} {h : Ω → β} (hmap : P₁.map g = P₂.map g)
    (hfac : ∀ ω₁ ω₂, g ω₁ = g ω₂ → h ω₁ = h ω₂) :
    P₁.map h = P₂.map h := by
  classical
  obtain ⟨ω₀, _⟩ := P₁.support_nonempty
  let f : α → β := fun a ↦ if ha : ∃ ω, g ω = a then h ha.choose else h ω₀
  have hfg : h = f ∘ g := funext fun ω ↦ by
    have hex : ∃ ω', g ω' = g ω := ⟨ω, rfl⟩
    simp only [Function.comp_apply, f, dite_eq_left hex]
    exact hfac ω hex.choose hex.choose_spec.symm
  rw [hfg, ← PMF.map_comp, ← PMF.map_comp, hmap]

private lemma map_eq_of_map_comp_injective {Ω α β : Type*} {P₁ P₂ : PMF Ω}
    {f : α → β} (hf : Function.Injective f) {g : Ω → α}
    (h : P₁.map (f ∘ g) = P₂.map (f ∘ g)) : P₁.map g = P₂.map g := by
  classical
  ext a
  have h1 := congrArg (fun q : PMF β ↦ q (f a)) h
  rw [PMF.map_apply, PMF.map_apply] at h1
  rw [PMF.map_apply, PMF.map_apply]
  simpa [hf.eq_iff] using h1

private lemma map_eq_pure_of_const_on_support {Ω E : Type*} (P : PMF Ω)
    {f : Ω → E} (c : E) (hf : ∀ ω, P ω ≠ 0 → f ω = c) :
    P.map f = PMF.pure c := by
  classical
  ext x
  rw [PMF.map_apply, PMF.pure_apply]
  by_cases hx : x = c
  · subst hx
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    refine (tsum_congr fun ω ↦ ?_).trans P.tsum_coe
    by_cases hP : P ω = 0
    · simp [hP]
    · simp [hf ω hP]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]
    refine tsum_eq_zero_iff.mpr fun ω ↦ ?_
    by_cases hP : P ω = 0
    · simp [hP]
    · simp [hf ω hP, hx]

private lemma eq_mul_toReal_iff {A B C D : ℝ≥0∞}
    (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hC : C ≠ ⊤) (hD : D ≠ ⊤) :
    A * B = C * D ↔ A.toReal * B.toReal = C.toReal * D.toReal := by
  rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul,
    ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top hA hB) (ENNReal.mul_ne_top hC hD)]

private lemma rvLE_finsetProd_mem {Ω : Type*} {n : ℕ} (x : Fin n → RVClass Ω)
    {S : Finset (Fin n)} {k : Fin n} (hk : k ∈ S) : rvLE (x k) (finsetProd x S) := by
  rw [rvLE_def, mul_comm, ← finsetProd_singleton x k,
    finsetProd_mul_eq_self_of_subset isIdempotentElem_rvClass x
      (Finset.singleton_subset_iff.mpr hk)]

end PMFHelpers

section ProbabilisticIndep

/-- Probabilistic conditional independence `X ⊥_P Y | Z` (`def:probabilistic_independence`),
encoded in zero-free product form `P(x, y, z) * P(z) = P(x, z) * P(y, z)`. -/
def PIndepFun {Ω E₁ E₂ E₃ : Type*} (P : PMF Ω)
    (X : Ω → E₁) (Y : Ω → E₂) (Z : Ω → E₃) : Prop :=
  ∀ (a : E₁) (b : E₂) (c : E₃),
    P.map (fun ω ↦ ((X ω, Y ω), Z ω)) ((a, b), c) * P.map Z c =
      P.map (fun ω ↦ (X ω, Z ω)) (a, c) * P.map (fun ω ↦ (Y ω, Z ω)) (b, c)

/-- Definitional equality for `PIndepFun`. -/
lemma pIndepFun_def {Ω E₁ E₂ E₃ : Type*} (P : PMF Ω)
    (X : Ω → E₁) (Y : Ω → E₂) (Z : Ω → E₃) :
    PIndepFun P X Y Z =
      ∀ (a : E₁) (b : E₂) (c : E₃),
        P.map (fun ω ↦ ((X ω, Y ω), Z ω)) ((a, b), c) * P.map Z c =
          P.map (fun ω ↦ (X ω, Z ω)) (a, c) * P.map (fun ω ↦ (Y ω, Z ω)) (b, c) := rfl

/-- Characterization of `PIndepFun`. -/
@[simp, grind =] lemma pIndepFun_iff {Ω E₁ E₂ E₃ : Type*} {P : PMF Ω}
    {X : Ω → E₁} {Y : Ω → E₂} {Z : Ω → E₃} :
    PIndepFun P X Y Z ↔
      ∀ (a : E₁) (b : E₂) (c : E₃),
        P.map (fun ω ↦ ((X ω, Y ω), Z ω)) ((a, b), c) * P.map Z c =
          P.map (fun ω ↦ (X ω, Z ω)) (a, c) * P.map (fun ω ↦ (Y ω, Z ω)) (b, c) := Iff.rfl

/-- Symmetry of probabilistic conditional independence: `PIndepFun P X Y Z → PIndepFun P Y X Z`. -/
theorem PIndepFun.symm {Ω E₁ E₂ E₃ : Type*} {P : PMF Ω}
    {X : Ω → E₁} {Y : Ω → E₂} {Z : Ω → E₃} (h : PIndepFun P X Y Z) :
    PIndepFun P Y X Z := by
  intro b a c
  have h1 : P.map (fun ω ↦ ((Y ω, X ω), Z ω)) ((b, a), c) =
      P.map (fun ω ↦ ((X ω, Y ω), Z ω)) ((a, b), c) :=
    map_eq_of_preimage_eq P fun ω ↦ by simp only [Prod.ext_iff, and_comm]
  rw [h1, mul_comm (P.map (fun ω ↦ (Y ω, Z ω)) (b, c))]
  exact h a b c

private lemma pIndepFun_of_ker_iff {Ω E₁ E₂ E₃ F₁ F₂ F₃ : Type*} (P : PMF Ω)
    {X : Ω → E₁} {X' : Ω → F₁} {Y : Ω → E₂} {Y' : Ω → F₂} {Z : Ω → E₃} {Z' : Ω → F₃}
    (hX : ∀ ω₁ ω₂, X ω₁ = X ω₂ ↔ X' ω₁ = X' ω₂)
    (hY : ∀ ω₁ ω₂, Y ω₁ = Y ω₂ ↔ Y' ω₁ = Y' ω₂)
    (hZ : ∀ ω₁ ω₂, Z ω₁ = Z ω₂ ↔ Z' ω₁ = Z' ω₂)
    (h : PIndepFun P X Y Z) : PIndepFun P X' Y' Z' := by
  classical
  intro a' b' c'
  by_cases hX' : ∃ ω₁, X' ω₁ = a'
  · by_cases hY' : ∃ ω₂, Y' ω₂ = b'
    · by_cases hZ' : ∃ ω₃, Z' ω₃ = c'
      · obtain ⟨ω₁, rfl⟩ := hX'
        obtain ⟨ω₂, rfl⟩ := hY'
        obtain ⟨ω₃, rfl⟩ := hZ'
        have h1 : P.map (fun ω ↦ ((X' ω, Y' ω), Z' ω)) ((X' ω₁, Y' ω₂), Z' ω₃) =
            P.map (fun ω ↦ ((X ω, Y ω), Z ω)) ((X ω₁, Y ω₂), Z ω₃) :=
          map_eq_of_preimage_eq P fun ω ↦ by
            simp only [Prod.ext_iff, (hX ω ω₁).symm, (hY ω ω₂).symm, (hZ ω ω₃).symm]
        have h2 : P.map Z' (Z' ω₃) = P.map Z (Z ω₃) :=
          map_eq_of_preimage_eq P fun ω ↦ (hZ ω ω₃).symm
        have h3 : P.map (fun ω ↦ (X' ω, Z' ω)) (X' ω₁, Z' ω₃) =
            P.map (fun ω ↦ (X ω, Z ω)) (X ω₁, Z ω₃) :=
          map_eq_of_preimage_eq P fun ω ↦ by
            simp only [Prod.ext_iff, (hX ω ω₁).symm, (hZ ω ω₃).symm]
        have h4 : P.map (fun ω ↦ (Y' ω, Z' ω)) (Y' ω₂, Z' ω₃) =
            P.map (fun ω ↦ (Y ω, Z ω)) (Y ω₂, Z ω₃) :=
          map_eq_of_preimage_eq P fun ω ↦ by
            simp only [Prod.ext_iff, (hY ω ω₂).symm, (hZ ω ω₃).symm]
        rw [h1, h2, h3, h4]
        exact h (X ω₁) (Y ω₂) (Z ω₃)
      · have hZ0 : P.map Z' c' = 0 := map_eq_zero_of_not_mem_range P Z' hZ'
        rw [hZ0, mul_zero, map_pair_eq_zero_right a' hZ0, zero_mul]
    · have hY0 : P.map Y' b' = 0 := map_eq_zero_of_not_mem_range P Y' hY'
      have hUV0 : P.map (fun ω ↦ ((X' ω, Y' ω), Z' ω)) ((a', b'), c') = 0 := by
        rw [map_eq_of_preimage_eq P (g := fun ω ↦ (Y' ω, (X' ω, Z' ω)))
          (a := ((a', b'), c')) (b := (b', (a', c')))
          fun ω ↦ by simp only [Prod.ext_iff]; tauto]
        exact map_pair_eq_zero_left hY0 (a', c')
      rw [hUV0, map_pair_eq_zero_left hY0 c', zero_mul, mul_zero]
  · have hX0 : P.map X' a' = 0 := map_eq_zero_of_not_mem_range P X' hX'
    have hUVW0 : P.map (fun ω ↦ ((X' ω, Y' ω), Z' ω)) ((a', b'), c') = 0 := by
      rw [map_eq_of_preimage_eq P (g := fun ω ↦ (X' ω, (Y' ω, Z' ω)))
        (a := ((a', b'), c')) (b := (a', (b', c')))
        fun ω ↦ by simp only [Prod.ext_iff]; tauto]
      exact map_pair_eq_zero_left hX0 (b', c')
    rw [hUVW0, map_pair_eq_zero_left hX0 c', zero_mul, zero_mul]

private lemma pIndepFun_congr_ker {Ω E₁ E₂ E₃ F₁ F₂ F₃ : Type*} (P : PMF Ω)
    {X : Ω → E₁} {X' : Ω → F₁} {Y : Ω → E₂} {Y' : Ω → F₂} {Z : Ω → E₃} {Z' : Ω → F₃}
    (hX : ∀ ω₁ ω₂, X ω₁ = X ω₂ ↔ X' ω₁ = X' ω₂)
    (hY : ∀ ω₁ ω₂, Y ω₁ = Y ω₂ ↔ Y' ω₁ = Y' ω₂)
    (hZ : ∀ ω₁ ω₂, Z ω₁ = Z ω₂ ↔ Z' ω₁ = Z' ω₂) :
    PIndepFun P X Y Z ↔ PIndepFun P X' Y' Z' :=
  ⟨pIndepFun_of_ker_iff P hX hY hZ, pIndepFun_of_ker_iff P
    (fun ω₁ ω₂ ↦ (hX ω₁ ω₂).symm) (fun ω₁ ω₂ ↦ (hY ω₁ ω₂).symm)
    (fun ω₁ ω₂ ↦ (hZ ω₁ ω₂).symm)⟩

/-- Representative independence of `PIndepFun` along `RVClass.ofFun` equality
(`def:probabilistic_independence`). -/
theorem pIndepFun_congr {Ω E₁ E₂ E₃ F₁ F₂ F₃ : Type*}
    [Finite E₁] [Finite E₂] [Finite E₃] [Finite F₁] [Finite F₂] [Finite F₃]
    (P : PMF Ω) {X : Ω → E₁} {X' : Ω → F₁} {Y : Ω → E₂} {Y' : Ω → F₂}
    {Z : Ω → E₃} {Z' : Ω → F₃}
    (hX : RVClass.ofFun X = RVClass.ofFun X')
    (hY : RVClass.ofFun Y = RVClass.ofFun Y')
    (hZ : RVClass.ofFun Z = RVClass.ofFun Z') :
    PIndepFun P X Y Z ↔ PIndepFun P X' Y' Z' :=
  pIndepFun_congr_ker P
    (fun ω₁ ω₂ ↦ Setoid.ext_iff.mp (congrArg RVClass.rel hX) ω₁ ω₂)
    (fun ω₁ ω₂ ↦ Setoid.ext_iff.mp (congrArg RVClass.rel hY) ω₁ ω₂)
    (fun ω₁ ω₂ ↦ Setoid.ext_iff.mp (congrArg RVClass.rel hZ) ω₁ ω₂)

/-- First conditional characterization (`P(x, y, z) = P(x | z) P(y, z)`) of `PIndepFun`
(`def:probabilistic_independence`). -/
theorem pIndepFun_iff_cond_mul {Ω E₁ E₂ E₃ : Type*} (P : PMF Ω)
    (X : Ω → E₁) (Y : Ω → E₂) (Z : Ω → E₃) :
    PIndepFun P X Y Z ↔
      (∀ c, P.map Z c = 0 → ∀ a b, P.map (fun ω ↦ ((X ω, Y ω), Z ω)) ((a, b), c) = 0) ∧
        ∀ c (hc : P.map Z c ≠ 0) a b,
          P.map (fun ω ↦ ((X ω, Y ω), Z ω)) ((a, b), c) =
            (P.fiberCond Z c hc).map X a * P.map (fun ω ↦ (Y ω, Z ω)) (b, c) := by
  constructor
  · intro h
    refine ⟨fun c hc a b ↦ map_pair_eq_zero_right (a, b) hc, fun c hc a b ↦ ?_⟩
    have h1 := h a b c
    rw [← fiberCond_map_mul_pair P Z X c hc a, mul_comm _ (P.map Z c),
      mul_comm ((P.fiberCond Z c hc).map X a) (P.map Z c), mul_assoc] at h1
    exact (ENNReal.mul_right_inj hc ((P.map Z).apply_ne_top c)).mp h1
  · rintro ⟨_, h⟩ a b c
    by_cases hc : P.map Z c = 0
    · rw [hc, map_pair_eq_zero_right b hc, mul_zero, mul_zero]
    · rw [h c hc a b, mul_assoc, mul_comm (P.map (fun ω ↦ (Y ω, Z ω)) (b, c)),
        ← mul_assoc, fiberCond_map_mul_pair P Z X c hc a]

/-- Second conditional characterization (`P(x, y | z) = P(x | z) P(y | z)`) of `PIndepFun`
(`def:probabilistic_independence`). -/
theorem pIndepFun_iff_fiberCond_mul {Ω E₁ E₂ E₃ : Type*} (P : PMF Ω)
    (X : Ω → E₁) (Y : Ω → E₂) (Z : Ω → E₃) :
    PIndepFun P X Y Z ↔
      ∀ c (hc : P.map Z c ≠ 0) a b,
        (P.fiberCond Z c hc).map (fun ω ↦ (X ω, Y ω)) (a, b) =
          (P.fiberCond Z c hc).map X a * (P.fiberCond Z c hc).map Y b := by
  have hmul_iff : ∀ c (hc : P.map Z c ≠ 0) a b,
      ((P.fiberCond Z c hc).map (fun ω ↦ (X ω, Y ω)) (a, b) =
        (P.fiberCond Z c hc).map X a * (P.fiberCond Z c hc).map Y b) ↔
      P.map (fun ω ↦ ((X ω, Y ω), Z ω)) ((a, b), c) * P.map Z c =
        P.map (fun ω ↦ (X ω, Z ω)) (a, c) * P.map (fun ω ↦ (Y ω, Z ω)) (b, c) := by
    intro c hc a b
    have hzt : P.map Z c ≠ ⊤ := (P.map Z).apply_ne_top c
    have h_lhs : (P.map Z c * P.map Z c) *
        (P.fiberCond Z c hc).map (fun ω ↦ (X ω, Y ω)) (a, b) =
        P.map (fun ω ↦ ((X ω, Y ω), Z ω)) ((a, b), c) * P.map Z c := by
      rw [mul_comm, ← mul_assoc, fiberCond_map_mul_pair P Z (fun ω ↦ (X ω, Y ω)) c hc (a, b)]
    have h_rhs : (P.map Z c * P.map Z c) *
        ((P.fiberCond Z c hc).map X a * (P.fiberCond Z c hc).map Y b) =
        P.map (fun ω ↦ (X ω, Z ω)) (a, c) * P.map (fun ω ↦ (Y ω, Z ω)) (b, c) := by
      calc (P.map Z c * P.map Z c) *
            ((P.fiberCond Z c hc).map X a * (P.fiberCond Z c hc).map Y b)
        _ = ((P.fiberCond Z c hc).map X a * P.map Z c) *
              ((P.fiberCond Z c hc).map Y b * P.map Z c) := by ac_rfl
        _ = P.map (fun ω ↦ (X ω, Z ω)) (a, c) * P.map (fun ω ↦ (Y ω, Z ω)) (b, c) := by
            rw [fiberCond_map_mul_pair P Z X c hc a, fiberCond_map_mul_pair P Z Y c hc b]
    rw [← ENNReal.mul_right_inj (mul_ne_zero hc hc) (ENNReal.mul_ne_top hzt hzt), h_lhs, h_rhs]
  constructor
  · intro h c hc a b
    exact (hmul_iff c hc a b).mpr (h a b c)
  · intro h a b c
    by_cases hc : P.map Z c = 0
    · rw [hc, map_pair_eq_zero_right b hc, mul_zero, mul_zero]
    · exact (hmul_iff c hc a b).mp (h c hc a b)

/-- Third conditional characterization (`P(x | y, z) = P(x | z)`) of `PIndepFun`
(`def:probabilistic_independence`). -/
theorem pIndepFun_iff_fiberCond_eq {Ω E₁ E₂ E₃ : Type*} (P : PMF Ω)
    (X : Ω → E₁) (Y : Ω → E₂) (Z : Ω → E₃) :
    PIndepFun P X Y Z ↔
      ∀ b c (hbc : P.map (fun ω ↦ (Y ω, Z ω)) (b, c) ≠ 0) (hc : P.map Z c ≠ 0) a,
        (P.fiberCond (fun ω ↦ (Y ω, Z ω)) (b, c) hbc).map X a =
          (P.fiberCond Z c hc).map X a := by
  have hmul_iff : ∀ b c (hbc : P.map (fun ω ↦ (Y ω, Z ω)) (b, c) ≠ 0)
      (hc : P.map Z c ≠ 0) a,
      ((P.fiberCond (fun ω ↦ (Y ω, Z ω)) (b, c) hbc).map X a =
        (P.fiberCond Z c hc).map X a) ↔
      P.map (fun ω ↦ ((X ω, Y ω), Z ω)) ((a, b), c) * P.map Z c =
        P.map (fun ω ↦ (X ω, Z ω)) (a, c) * P.map (fun ω ↦ (Y ω, Z ω)) (b, c) := by
    intro b c hbc hc a
    have hbct : P.map (fun ω ↦ (Y ω, Z ω)) (b, c) ≠ ⊤ := (P.map _).apply_ne_top (b, c)
    have hzt : P.map Z c ≠ ⊤ := (P.map Z).apply_ne_top c
    have h_lhs : (P.map (fun ω ↦ (Y ω, Z ω)) (b, c) * P.map Z c) *
        (P.fiberCond (fun ω ↦ (Y ω, Z ω)) (b, c) hbc).map X a =
        P.map (fun ω ↦ ((X ω, Y ω), Z ω)) ((a, b), c) * P.map Z c := by
      rw [mul_comm, fiberCond_map_apply P (fun ω ↦ (Y ω, Z ω)) X (b, c) hbc a,
        map_eq_of_preimage_eq P (g := fun ω ↦ ((X ω, Y ω), Z ω)) (a := ((b, c), a))
          (b := ((a, b), c)) fun ω ↦ by simp only [Prod.ext_iff]; tauto,
        ← mul_assoc, ENNReal.div_mul_cancel hbc hbct]
    have h_rhs : (P.map (fun ω ↦ (Y ω, Z ω)) (b, c) * P.map Z c) *
        (P.fiberCond Z c hc).map X a =
        P.map (fun ω ↦ (X ω, Z ω)) (a, c) * P.map (fun ω ↦ (Y ω, Z ω)) (b, c) := by
      calc (P.map (fun ω ↦ (Y ω, Z ω)) (b, c) * P.map Z c) * (P.fiberCond Z c hc).map X a
        _ = ((P.fiberCond Z c hc).map X a * P.map Z c) *
              P.map (fun ω ↦ (Y ω, Z ω)) (b, c) := by ac_rfl
        _ = P.map (fun ω ↦ (X ω, Z ω)) (a, c) * P.map (fun ω ↦ (Y ω, Z ω)) (b, c) := by
            rw [fiberCond_map_mul_pair P Z X c hc a]
    rw [← ENNReal.mul_right_inj (mul_ne_zero hbc hc) (ENNReal.mul_ne_top hbct hzt),
      h_lhs, h_rhs]
  constructor
  · intro h b c hbc hc a
    exact (hmul_iff b c hbc hc a).mpr (h a b c)
  · intro h a b c
    by_cases hbc : P.map (fun ω ↦ (Y ω, Z ω)) (b, c) = 0
    · have h1 : P.map (fun ω ↦ ((X ω, Y ω), Z ω)) ((a, b), c) = 0 := by
        rw [map_eq_of_preimage_eq P (g := fun ω ↦ (X ω, (Y ω, Z ω))) (a := ((a, b), c))
          (b := (a, (b, c))) fun ω ↦ by simp only [Prod.ext_iff]; tauto]
        exact map_pair_eq_zero_right a hbc
      rw [h1, hbc, zero_mul, mul_zero]
    · exact (hmul_iff b c hbc (map_pair_ne_zero_right hbc) a).mp
        (h b c hbc (map_pair_ne_zero_right hbc) a)

/-- Probabilistic conditional independence `x ⊥_P y | z` on equivalence classes `RVClass Ω`. -/
def PIndep {Ω : Type*} (P : PMF Ω) (x y z : RVClass Ω) : Prop :=
  PIndepFun P x.proj y.proj z.proj

/-- Definitional equality for `PIndep`. -/
lemma pIndep_def {Ω : Type*} (P : PMF Ω) (x y z : RVClass Ω) :
    PIndep P x y z = PIndepFun P x.proj y.proj z.proj := rfl

/-- Characterization of `PIndep`. -/
@[simp, grind =] lemma pIndep_iff {Ω : Type*} {P : PMF Ω} {x y z : RVClass Ω} :
    PIndep P x y z ↔ PIndepFun P x.proj y.proj z.proj := Iff.rfl

/-- Symmetry of `PIndep`. -/
theorem PIndep.symm {Ω : Type*} {P : PMF Ω} {x y z : RVClass Ω} (h : PIndep P x y z) :
    PIndep P y x z :=
  PIndepFun.symm h

/-- Equivalence between `PIndep` on `RVClass.ofFun` classes and `PIndepFun` on representatives. -/
theorem pIndep_ofFun_iff {Ω E₁ E₂ E₃ : Type*} [Finite E₁] [Finite E₂] [Finite E₃]
    (P : PMF Ω) (X : Ω → E₁) (Y : Ω → E₂) (Z : Ω → E₃) :
    PIndep P (RVClass.ofFun X) (RVClass.ofFun Y) (RVClass.ofFun Z) ↔ PIndepFun P X Y Z := by
  rw [pIndep_iff]
  refine pIndepFun_congr_ker P ?_ ?_ ?_
  · intro ω₁ ω₂; exact Quotient.eq (r := (RVClass.ofFun X).rel)
  · intro ω₁ ω₂; exact Quotient.eq (r := (RVClass.ofFun Y).rel)
  · intro ω₁ ω₂; exact Quotient.eq (r := (RVClass.ofFun Z).rel)

private lemma pmf_map_eq_toMeasure_real {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSingletonClass E] (P : PMF Ω)
    {f : Ω → E} (hf : Measurable f) (e : E) :
    (P.map f e).toReal = P.toMeasure.real (f ⁻¹' {e}) := by
  rw [Measure.real, ← Measure.map_apply hf (measurableSet_singleton e),
    PMF.toMeasure_map f P hf, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton e)]

/-- Characterization of probabilistic conditional independence by vanishing conditional mutual
information (`eq:equivalence`). -/
theorem pIndepFun_iff_condMutualInfoRVReal_eq_zero {Ω E₁ E₂ E₃ : Type*}
    [MeasurableSpace Ω] [Fintype E₁] [Fintype E₂] [Fintype E₃]
    [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace E₃]
    [MeasurableSingletonClass E₁] [MeasurableSingletonClass E₂] [MeasurableSingletonClass E₃]
    (P : PMF Ω) {X : Ω → E₁} {Y : Ω → E₂} {Z : Ω → E₃}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    PIndepFun P X Y Z ↔ InformationTheory.condMutualInfoRVReal X Y Z P.toMeasure = 0 := by
  rw [InformationTheory.condMutualInfoRVReal_eq_zero_iff
    hX.aemeasurable hY.aemeasurable hZ.aemeasurable, pIndepFun_iff]
  refine forall₃_congr fun a b c ↦ ?_
  have h1 : P.toMeasure.real (X ⁻¹' {a} ∩ (Y ⁻¹' {b} ∩ Z ⁻¹' {c})) =
      (P.map (fun ω ↦ ((X ω, Y ω), Z ω)) ((a, b), c)).toReal := by
    rw [pmf_map_eq_toMeasure_real P ((hX.prodMk hY).prodMk hZ) ((a, b), c)]
    congr 1; ext ω; simp [Prod.ext_iff, and_assoc]
  have h2 : P.toMeasure.real (Z ⁻¹' {c}) = (P.map Z c).toReal :=
    (pmf_map_eq_toMeasure_real P hZ c).symm
  have h3 : P.toMeasure.real (X ⁻¹' {a} ∩ Z ⁻¹' {c}) =
      (P.map (fun ω ↦ (X ω, Z ω)) (a, c)).toReal := by
    rw [pmf_map_eq_toMeasure_real P (hX.prodMk hZ) (a, c)]
    congr 1; ext ω; simp [Prod.ext_iff]
  have h4 : P.toMeasure.real (Y ⁻¹' {b} ∩ Z ⁻¹' {c}) =
      (P.map (fun ω ↦ (Y ω, Z ω)) (b, c)).toReal := by
    rw [pmf_map_eq_toMeasure_real P (hY.prodMk hZ) (b, c)]
    congr 1; ext ω; simp [Prod.ext_iff]
  rw [h1, h2, h3, h4, ← eq_mul_toReal_iff ((P.map _).apply_ne_top _) ((P.map _).apply_ne_top _)
    ((P.map _).apply_ne_top _) ((P.map _).apply_ne_top _)]

/-- Equivalence between `PIndep` and vanishing degree-2 conditional interaction information
(`eq:equivalence`). -/
theorem pIndep_iff_condInteractionInfo_eq_zero {Ω : Type*} [Countable Ω]
    (P : PMF Ω) (x y z : RVClass Ω) :
    PIndep P x y z ↔ condInteractionInfo z ![x, y] P = 0 := by
  let _ : MeasurableSpace Ω := ⊤
  let _ := x.fintypeQuot
  let _ := y.fintypeQuot
  let _ := z.fintypeQuot
  let _ : MeasurableSpace (Quotient x.rel) := ⊤
  let _ : MeasurableSpace (Quotient y.rel) := ⊤
  let _ : MeasurableSpace (Quotient z.rel) := ⊤
  have _ : MeasurableSingletonClass (Quotient x.rel) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (Quotient y.rel) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (Quotient z.rel) := ⟨fun _ ↦ trivial⟩
  have hx : Measurable x.proj := fun _ _ ↦ trivial
  have hy : Measurable y.proj := fun _ _ ↦ trivial
  have hz : Measurable z.proj := fun _ _ ↦ trivial
  have hci : condInteractionInfo z ![x, y] P =
      InformationTheory.condMutualInfoRVReal x.proj y.proj z.proj P.toMeasure := by
    conv_lhs => rw [← RVClass.ofFun_proj x, ← RVClass.ofFun_proj y, ← RVClass.ofFun_proj z]
    exact condInteractionInfo_two_eq_condMutualInfoRVReal hx hy hz P
  rw [hci, ← pIndepFun_iff_condMutualInfoRVReal_eq_zero P hx hy hz, pIndep_iff]

private lemma pIndep_mul_left_iff {Ω : Type*} (P : PMF Ω) (w x y z : RVClass Ω) :
    PIndep P (w * x) y z ↔ PIndepFun P (fun ω ↦ (w.proj ω, x.proj ω)) y.proj z.proj := by
  let _ := w.fintypeQuot
  let _ := x.fintypeQuot
  have hwx : w * x = RVClass.ofFun (fun ω ↦ (w.proj ω, x.proj ω)) := by
    rw [ofFun_prodMk, RVClass.ofFun_proj, RVClass.ofFun_proj]
  rw [pIndep_iff, hwx]
  exact pIndepFun_congr_ker P
    (fun ω₁ ω₂ ↦ Quotient.eq (r := (RVClass.ofFun (fun ω ↦ (w.proj ω, x.proj ω))).rel))
    (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)

private lemma pIndep_cond_mul_iff {Ω : Type*} (P : PMF Ω) (w y x z : RVClass Ω) :
    PIndep P w y (x * z) ↔ PIndepFun P w.proj y.proj (fun ω ↦ (x.proj ω, z.proj ω)) := by
  let _ := x.fintypeQuot
  let _ := z.fintypeQuot
  have hxz : x * z = RVClass.ofFun (fun ω ↦ (x.proj ω, z.proj ω)) := by
    rw [ofFun_prodMk, RVClass.ofFun_proj, RVClass.ofFun_proj]
  rw [pIndep_iff, hxz]
  exact pIndepFun_congr_ker P (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
    (fun ω₁ ω₂ ↦ Quotient.eq (r := (RVClass.ofFun (fun ω ↦ (x.proj ω, z.proj ω))).rel))

/-- Probabilistic conditional independence `PIndep P` satisfies the separoid axioms (S1)–(S5)
on `RVClass Ω` (`pro:forms_a_separoid`). -/
theorem isSeparoid_pIndep {Ω : Type*} (P : PMF Ω) : IsSeparoid (PIndep P) := by
  have hS3 : ∀ ⦃w x y z : RVClass Ω⦄, PIndep P (w * x) y z → PIndep P x y z := by
    intro w x y z h
    let _ := w.fintypeQuot
    have h' := (pIndep_mul_left_iff P w x y z).mp h
    intro a b c
    have hsum : ∑ u : Quotient w.rel,
        P.map (fun ω ↦ (((w.proj ω, x.proj ω), y.proj ω), z.proj ω)) (((u, a), b), c) *
          P.map z.proj c =
        ∑ u : Quotient w.rel,
          P.map (fun ω ↦ ((w.proj ω, x.proj ω), z.proj ω)) ((u, a), c) *
            P.map (fun ω ↦ (y.proj ω, z.proj ω)) (b, c) :=
      Finset.sum_congr rfl fun u _ ↦ h' (u, a) b c
    rw [← Finset.sum_mul, ← Finset.sum_mul] at hsum
    have hL : (∑ u : Quotient w.rel,
        P.map (fun ω ↦ (((w.proj ω, x.proj ω), y.proj ω), z.proj ω)) (((u, a), b), c)) =
        P.map (fun ω ↦ ((x.proj ω, y.proj ω), z.proj ω)) ((a, b), c) := by
      rw [← sum_map_pair_fst P w.proj (fun ω ↦ ((x.proj ω, y.proj ω), z.proj ω)) ((a, b), c)]
      exact Finset.sum_congr rfl fun u _ ↦
        map_eq_of_preimage_eq P fun ω ↦ by simp only [Prod.ext_iff]; tauto
    have hR : (∑ u : Quotient w.rel,
        P.map (fun ω ↦ ((w.proj ω, x.proj ω), z.proj ω)) ((u, a), c)) =
        P.map (fun ω ↦ (x.proj ω, z.proj ω)) (a, c) := by
      rw [← sum_map_pair_fst P w.proj (fun ω ↦ (x.proj ω, z.proj ω)) (a, c)]
      exact Finset.sum_congr rfl fun u _ ↦
        map_eq_of_preimage_eq P fun ω ↦ by simp only [Prod.ext_iff]; tauto
    rwa [hL, hR] at hsum
  refine ⟨fun _ _ _ h ↦ h.symm, ?_, hS3, ?_, ?_⟩
  · intro w y z hwz a b c
    have hle : z.rel ≤ w.rel := rvLE_iff_rel_le.mp ((rvLE_def w z).mpr hwz)
    obtain ⟨ω₀, rfl⟩ := Quotient.exists_rep c
    have hiff_z : ∀ ω, z.proj ω = z.proj ω₀ → w.proj ω = w.proj ω₀ := fun ω h ↦
      Quotient.sound (hle (Quotient.exact h))
    by_cases ha : a = w.proj ω₀
    · subst ha
      have hL : P.map (fun ω ↦ ((w.proj ω, y.proj ω), z.proj ω)) ((w.proj ω₀, b), z.proj ω₀) =
          P.map (fun ω ↦ (y.proj ω, z.proj ω)) (b, z.proj ω₀) :=
        map_eq_of_preimage_eq P fun ω ↦ by
          simp only [Prod.ext_iff]; exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨hiff_z ω h.2, h.1⟩, h.2⟩⟩
      have hR : P.map (fun ω ↦ (w.proj ω, z.proj ω)) (w.proj ω₀, z.proj ω₀) =
          P.map z.proj (z.proj ω₀) :=
        map_eq_of_preimage_eq P fun ω ↦ by
          simp only [Prod.ext_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hiff_z ω h, h⟩⟩
      change P.map (fun ω ↦ ((w.proj ω, y.proj ω), z.proj ω)) ((w.proj ω₀, b), z.proj ω₀) *
          P.map z.proj (z.proj ω₀) =
        P.map (fun ω ↦ (w.proj ω, z.proj ω)) (w.proj ω₀, z.proj ω₀) *
          P.map (fun ω ↦ (y.proj ω, z.proj ω)) (b, z.proj ω₀)
      rw [hL, hR, mul_comm]
    · have hL : P.map (fun ω ↦ ((w.proj ω, y.proj ω), z.proj ω)) ((a, b), z.proj ω₀) = 0 :=
        map_eq_zero_of_forall P _ fun ω heq ↦ False.elim
          (ha ((congrArg (fun p ↦ p.1.1) heq.symm).trans (hiff_z ω (congrArg Prod.snd heq))))
      have hR : P.map (fun ω ↦ (w.proj ω, z.proj ω)) (a, z.proj ω₀) = 0 :=
        map_eq_zero_of_forall P _ fun ω heq ↦ False.elim
          (ha ((congrArg Prod.fst heq.symm).trans (hiff_z ω (congrArg Prod.snd heq))))
      change P.map (fun ω ↦ ((w.proj ω, y.proj ω), z.proj ω)) ((a, b), z.proj ω₀) *
          P.map z.proj (z.proj ω₀) =
        P.map (fun ω ↦ (w.proj ω, z.proj ω)) (a, z.proj ω₀) *
          P.map (fun ω ↦ (y.proj ω, z.proj ω)) (b, z.proj ω₀)
      rw [hL, hR, zero_mul, zero_mul]
  · intro w x y z h
    have h3 : PIndep P x y z := hS3 h
    have h' := (pIndep_mul_left_iff P w x y z).mp h
    rw [pIndep_cond_mul_iff]
    intro a b ⟨c₁, c₂⟩
    by_cases hyz : P.map (fun ω ↦ (y.proj ω, z.proj ω)) (b, c₂) = 0
    · have hL : P.map (fun ω ↦ ((w.proj ω, y.proj ω), (x.proj ω, z.proj ω)))
          ((a, b), (c₁, c₂)) = 0 := by
        rw [map_eq_of_preimage_eq P (g := fun ω ↦ ((w.proj ω, x.proj ω), (y.proj ω, z.proj ω)))
          (a := ((a, b), (c₁, c₂))) (b := ((a, c₁), (b, c₂)))
          fun ω ↦ by simp only [Prod.ext_iff]; tauto]
        exact map_pair_eq_zero_right (a, c₁) hyz
      have hR : P.map (fun ω ↦ (y.proj ω, (x.proj ω, z.proj ω))) (b, (c₁, c₂)) = 0 := by
        rw [map_eq_of_preimage_eq P (g := fun ω ↦ (x.proj ω, (y.proj ω, z.proj ω)))
          (a := (b, (c₁, c₂))) (b := (c₁, (b, c₂)))
          fun ω ↦ by simp only [Prod.ext_iff]; tauto]
        exact map_pair_eq_zero_right c₁ hyz
      rw [hL, hR, zero_mul, mul_zero]
    · have hzc : P.map z.proj c₂ ≠ 0 := map_pair_ne_zero_right hyz
      have hpz_ne : (P.map z.proj c₂).toReal ≠ 0 :=
        (ENNReal.toReal_pos hzc ((P.map z.proj).apply_ne_top c₂)).ne'
      rw [map_eq_of_preimage_eq P (g := fun ω ↦ (((w.proj ω, x.proj ω), y.proj ω), z.proj ω))
          (a := ((a, b), (c₁, c₂))) (b := (((a, c₁), b), c₂))
          (fun ω ↦ by simp only [Prod.ext_iff]; tauto),
        map_eq_of_preimage_eq P (g := fun ω ↦ ((w.proj ω, x.proj ω), z.proj ω))
          (a := (a, (c₁, c₂))) (b := ((a, c₁), c₂))
          (fun ω ↦ by simp only [Prod.ext_iff]; tauto),
        map_eq_of_preimage_eq P (g := fun ω ↦ ((x.proj ω, y.proj ω), z.proj ω))
          (a := (b, (c₁, c₂))) (b := ((c₁, b), c₂))
          (fun ω ↦ by simp only [Prod.ext_iff]; tauto),
        eq_mul_toReal_iff ((P.map _).apply_ne_top _) ((P.map _).apply_ne_top _)
          ((P.map _).apply_ne_top _) ((P.map _).apply_ne_top _)]
      have hh := (eq_mul_toReal_iff ((P.map _).apply_ne_top _) ((P.map _).apply_ne_top _)
        ((P.map _).apply_ne_top _) ((P.map _).apply_ne_top _)).mp (h' (a, c₁) b c₂)
      have hh3 := (eq_mul_toReal_iff ((P.map _).apply_ne_top _) ((P.map _).apply_ne_top _)
        ((P.map _).apply_ne_top _) ((P.map _).apply_ne_top _)).mp (h3 c₁ b c₂)
      refine mul_right_cancel₀ hpz_ne ?_
      calc _ * (P.map (fun ω ↦ (x.proj ω, z.proj ω)) (c₁, c₂)).toReal * (P.map z.proj c₂).toReal
        _ = (_ * (P.map z.proj c₂).toReal) *
              (P.map (fun ω ↦ (x.proj ω, z.proj ω)) (c₁, c₂)).toReal := by ring
        _ = (P.map (fun ω ↦ ((w.proj ω, x.proj ω), z.proj ω)) ((a, c₁), c₂)).toReal *
              ((P.map (fun ω ↦ (x.proj ω, z.proj ω)) (c₁, c₂)).toReal *
                (P.map (fun ω ↦ (y.proj ω, z.proj ω)) (b, c₂)).toReal) := by rw [hh]; ring
        _ = _ := by rw [← hh3]; ring
  · intro w x y z h1 h2
    have h1' := (pIndep_cond_mul_iff P w y x z).mp h1
    rw [pIndep_mul_left_iff]
    intro ⟨a₁, a₂⟩ b c
    by_cases hxz0 : P.map (fun ω ↦ (x.proj ω, z.proj ω)) (a₂, c) = 0
    · have hL : P.map (fun ω ↦ (((w.proj ω, x.proj ω), y.proj ω), z.proj ω))
          (((a₁, a₂), b), c) = 0 := by
        rw [map_eq_of_preimage_eq P (g := fun ω ↦ ((w.proj ω, y.proj ω), (x.proj ω, z.proj ω)))
          (a := (((a₁, a₂), b), c)) (b := ((a₁, b), (a₂, c)))
          fun ω ↦ by simp only [Prod.ext_iff]; tauto]
        exact map_pair_eq_zero_right (a₁, b) hxz0
      have hR : P.map (fun ω ↦ ((w.proj ω, x.proj ω), z.proj ω)) ((a₁, a₂), c) = 0 := by
        rw [map_eq_of_preimage_eq P (g := fun ω ↦ (w.proj ω, (x.proj ω, z.proj ω)))
          (a := ((a₁, a₂), c)) (b := (a₁, (a₂, c)))
          fun ω ↦ by simp only [Prod.ext_iff]; tauto]
        exact map_pair_eq_zero_right a₁ hxz0
      rw [hL, hR, zero_mul, zero_mul]
    · have hpxz_ne : (P.map (fun ω ↦ (x.proj ω, z.proj ω)) (a₂, c)).toReal ≠ 0 :=
        (ENNReal.toReal_pos hxz0 ((P.map _).apply_ne_top (a₂, c))).ne'
      have hh1 := h1' a₁ b (a₂, c)
      rw [map_eq_of_preimage_eq P (g := fun ω ↦ (((w.proj ω, x.proj ω), y.proj ω), z.proj ω))
          (a := ((a₁, b), (a₂, c))) (b := (((a₁, a₂), b), c))
          (fun ω ↦ by simp only [Prod.ext_iff]; tauto),
        map_eq_of_preimage_eq P (g := fun ω ↦ ((w.proj ω, x.proj ω), z.proj ω))
          (a := (a₁, (a₂, c))) (b := ((a₁, a₂), c))
          (fun ω ↦ by simp only [Prod.ext_iff]; tauto),
        map_eq_of_preimage_eq P (g := fun ω ↦ ((x.proj ω, y.proj ω), z.proj ω))
          (a := (b, (a₂, c))) (b := ((a₂, b), c))
          (fun ω ↦ by simp only [Prod.ext_iff]; tauto)] at hh1
      have hh1r := (eq_mul_toReal_iff ((P.map _).apply_ne_top _) ((P.map _).apply_ne_top _)
        ((P.map _).apply_ne_top _) ((P.map _).apply_ne_top _)).mp hh1
      have hh2r := (eq_mul_toReal_iff ((P.map _).apply_ne_top _) ((P.map _).apply_ne_top _)
        ((P.map _).apply_ne_top _) ((P.map _).apply_ne_top _)).mp (h2 a₂ b c)
      rw [eq_mul_toReal_iff ((P.map _).apply_ne_top _) ((P.map _).apply_ne_top _)
        ((P.map _).apply_ne_top _) ((P.map _).apply_ne_top _)]
      refine mul_right_cancel₀ hpxz_ne ?_
      calc _ * (P.map z.proj c).toReal * (P.map (fun ω ↦ (x.proj ω, z.proj ω)) (a₂, c)).toReal
        _ = (_ * (P.map (fun ω ↦ (x.proj ω, z.proj ω)) (a₂, c)).toReal) *
              (P.map z.proj c).toReal := by ring
        _ = (P.map (fun ω ↦ ((w.proj ω, x.proj ω), z.proj ω)) ((a₁, a₂), c)).toReal *
              ((P.map (fun ω ↦ ((x.proj ω, y.proj ω), z.proj ω)) ((a₂, b), c)).toReal *
                (P.map z.proj c).toReal) := by rw [hh1r]; ring
        _ = _ := by rw [hh2r]; ring

/-- Left monotonicity of `PIndep` under `rvLE`. -/
lemma PIndep.mono_left {Ω : Type*} {P : PMF Ω} {u u' v z : RVClass Ω}
    (h : PIndep P u v z) (hle : rvLE u' u) : PIndep P u' v z := by
  have hu : u = u' * u := ((rvLE_def u' u).mp hle).symm
  rw [hu] at h
  exact (isSeparoid_pIndep P).decomp_left h

/-- Right monotonicity of `PIndep` under `rvLE`. -/
lemma PIndep.mono_right {Ω : Type*} {P : PMF Ω} {u v v' z : RVClass Ω}
    (h : PIndep P u v z) (hle : rvLE v' v) : PIndep P u v' z :=
  ((h.symm).mono_left hle).symm

end ProbabilisticIndep

section ProbabilisticSpecializations

/-- Conditional mutual `P`-independence (`ter:probabilistic_terminology`). -/
def IsPCondMutIndep {Ω : Type*} {n : ℕ} (P : PMF Ω) (x : Fin n → RVClass Ω)
    (y : RVClass Ω) : Prop :=
  IsCondMutIndep (PIndep P) x y

/-- Definitional equality for `IsPCondMutIndep`. -/
lemma isPCondMutIndep_def {Ω : Type*} {n : ℕ} (P : PMF Ω) (x : Fin n → RVClass Ω)
    (y : RVClass Ω) :
    IsPCondMutIndep P x y = IsCondMutIndep (PIndep P) x y := rfl

/-- Characterization of `IsPCondMutIndep`. -/
@[simp, grind =] lemma isPCondMutIndep_iff {Ω : Type*} {n : ℕ} {P : PMF Ω}
    {x : Fin n → RVClass Ω} {y : RVClass Ω} :
    IsPCondMutIndep P x y ↔ IsCondMutIndep (PIndep P) x y := Iff.rfl

/-- Disjoint block-product characterization of `IsPCondMutIndep`. -/
theorem isPCondMutIndep_iff_disjoint_finsetProd {Ω : Type*} {n : ℕ} (P : PMF Ω)
    (x : Fin n → RVClass Ω) (y : RVClass Ω) :
    IsPCondMutIndep P x y ↔
      ∀ ⦃I₁ I₂ : Finset (Fin n)⦄, Disjoint I₁ I₂ →
        PIndep P (finsetProd x I₁) (finsetProd x I₂) y :=
  isCondMutIndep_iff_disjoint_finsetProd (isSeparoid_pIndep P) x y

/-- Full conditional mutual `P`-independence ($P$-FCMI) (`ter:probabilistic_terminology`). -/
def IsPFCMI {Ω : Type*} {n q : ℕ} (P : PMF Ω) (x : Fin n → RVClass Ω)
    (K : CondPartition n q) : Prop :=
  IsFCMI (PIndep P) x K

/-- Definitional equality for `IsPFCMI`. -/
lemma isPFCMI_def {Ω : Type*} {n q : ℕ} (P : PMF Ω) (x : Fin n → RVClass Ω)
    (K : CondPartition n q) :
    IsPFCMI P x K = IsFCMI (PIndep P) x K := rfl

/-- Characterization of `IsPFCMI`. -/
@[simp, grind =] lemma isPFCMI_iff {Ω : Type*} {n q : ℕ} {P : PMF Ω}
    {x : Fin n → RVClass Ω} {K : CondPartition n q} :
    IsPFCMI P x K ↔ IsFCMI (PIndep P) x K := Iff.rfl

/-- $P$-Markov random field wrt a simple graph `G` (`def:global_markov_property`). -/
noncomputable def IsPMRF {Ω : Type*} {n : ℕ} (P : PMF Ω) (G : SimpleGraph (Fin n))
    (x : Fin n → RVClass Ω) : Prop :=
  IsSeparoidMRF G (PIndep P) x

/-- Definitional equality for `IsPMRF`. -/
lemma isPMRF_def {Ω : Type*} {n : ℕ} (P : PMF Ω) (G : SimpleGraph (Fin n))
    (x : Fin n → RVClass Ω) :
    IsPMRF P G x = IsSeparoidMRF G (PIndep P) x := rfl

/-- Characterization of `IsPMRF`. -/
@[simp, grind =] lemma isPMRF_iff {Ω : Type*} {n : ℕ} {P : PMF Ω}
    {G : SimpleGraph (Fin n)} {x : Fin n → RVClass Ω} :
    IsPMRF P G x ↔ IsSeparoidMRF G (PIndep P) x := Iff.rfl

/-- Cutset characterization of `IsPMRF` (`pro:equivalence_global_markov`). -/
theorem isPMRF_iff_hasCutsetProp {Ω : Type*} {n : ℕ} (P : PMF Ω)
    (G : SimpleGraph (Fin n)) (x : Fin n → RVClass Ω) :
    IsPMRF P G x ↔ HasCutsetProp G (PIndep P) x :=
  isSeparoidMRF_iff_hasCutsetProp (isSeparoid_pIndep P) G x

/-- Cutset conditional-partition FCMI characterization of `IsPMRF`. -/
theorem isPMRF_iff_cutset_fcmi {Ω : Type*} {n : ℕ} (P : PMF Ω)
    (G : SimpleGraph (Fin n)) (x : Fin n → RVClass Ω) :
    IsPMRF P G x ↔ ∀ U : Finset (Fin n), IsCutset G U → IsPFCMI P x (cutsetCondPartition G U) :=
  (isPMRF_iff_hasCutsetProp P G x).trans (hasCutsetProp_iff_condPartition G (PIndep P) x)

/-- $P$-Markov chain (`def:markov_chain`). -/
def IsPMarkovChain {Ω : Type*} {n : ℕ} (P : PMF Ω) (x : Fin n → RVClass Ω) : Prop :=
  IsSeparoidMarkovChain (PIndep P) x

/-- Definitional equality for `IsPMarkovChain`. -/
lemma isPMarkovChain_def {Ω : Type*} {n : ℕ} (P : PMF Ω) (x : Fin n → RVClass Ω) :
    IsPMarkovChain P x = IsSeparoidMarkovChain (PIndep P) x := rfl

/-- Characterization of `IsPMarkovChain`. -/
@[simp, grind =] lemma isPMarkovChain_iff {Ω : Type*} {n : ℕ} {P : PMF Ω}
    {x : Fin n → RVClass Ω} :
    IsPMarkovChain P x ↔ IsSeparoidMarkovChain (PIndep P) x := Iff.rfl

/-- Future–past characterization of `IsPMarkovChain`. -/
theorem isPMarkovChain_iff_future_past {Ω : Type*} {n : ℕ} (P : PMF Ω)
    (x : Fin n → RVClass Ω) :
    IsPMarkovChain P x ↔
      ∀ i : Fin n, i.val + 1 < n →
        PIndep P (finsetProd x (Finset.univ.filter fun j : Fin n ↦ i.val < j.val))
          (finsetProd x (Finset.univ.filter fun j : Fin n ↦ j.val < i.val)) (x i) :=
  isSeparoidMarkovChain_iff_future_past (isSeparoid_pIndep P) x

/-- Equivalence between `IsPMarkovChain` and `IsPMRF` wrt `SimpleGraph.pathGraph n`. -/
theorem isPMarkovChain_iff_isPMRF {Ω : Type*} {n : ℕ} (P : PMF Ω)
    (x : Fin n → RVClass Ω) :
    IsPMarkovChain P x ↔ IsPMRF P (SimpleGraph.pathGraph n) x :=
  isSeparoidMarkovChain_iff_isSeparoidMRF (isSeparoid_pIndep P) x

end ProbabilisticSpecializations

section StabilityUnderConditioning

/-- Absolute continuity `P ≪ Q` between probability mass functions (`def:absolutely_continuous`). -/
def IsACPMF {Ω : Type*} (P Q : PMF Ω) : Prop :=
  ∀ ω : Ω, Q ω = 0 → P ω = 0

/-- Definitional equality for `IsACPMF`. -/
lemma isACPMF_def {Ω : Type*} (P Q : PMF Ω) :
    IsACPMF P Q = ∀ ω : Ω, Q ω = 0 → P ω = 0 := rfl

/-- Characterization of `IsACPMF`. -/
@[simp, grind =] lemma isACPMF_iff {Ω : Type*} {P Q : PMF Ω} :
    IsACPMF P Q ↔ ∀ ω : Ω, Q ω = 0 → P ω = 0 := Iff.rfl

/-- Support-inclusion characterization of `IsACPMF`. -/
lemma isACPMF_iff_support_subset {Ω : Type*} {P Q : PMF Ω} :
    IsACPMF P Q ↔ P.support ⊆ Q.support := by
  simp only [isACPMF_iff, Set.subset_def, PMF.mem_support_iff, ne_eq]
  exact ⟨fun h ω hP hQ ↦ hP (h ω hQ), fun h ω hQ ↦ not_not.mp fun hP ↦ h ω hP hQ⟩

/-- Reflexivity of `IsACPMF`. -/
lemma isACPMF_refl {Ω : Type*} (P : PMF Ω) : IsACPMF P P := fun _ h ↦ h

/-- Transitivity of `IsACPMF`. -/
lemma isACPMF_trans {Ω : Type*} {P Q R : PMF Ω}
    (hPQ : IsACPMF P Q) (hQR : IsACPMF Q R) : IsACPMF P R :=
  fun ω hR ↦ hPQ ω (hQR ω hR)

/-- Absolute continuity is preserved under pushforward `PMF.map`. -/
lemma IsACPMF.map {Ω E : Type*} {P Q : PMF Ω} (h : IsACPMF P Q) (f : Ω → E) :
    IsACPMF (P.map f) (Q.map f) := by
  classical
  intro y hy
  rw [PMF.map_apply, tsum_eq_zero_iff] at hy ⊢
  intro ω
  have hω := hy ω
  by_cases hfy : y = f ω
  · simp only [hfy, ↓reduceIte] at hω ⊢
    exact h ω hω
  · simp [hfy]

/-- Positive-mass fibers propagate from `P` to `Q` under `IsACPMF P Q`. -/
lemma IsACPMF.map_ne_zero {Ω E : Type*} {P Q : PMF Ω} (h : IsACPMF P Q) (f : Ω → E) (y : E)
    (hy : P.map f y ≠ 0) : Q.map f y ≠ 0 :=
  fun h0 ↦ hy (h.map f y h0)

/-- Absolute continuity is preserved under fiber conditioning `PMF.fiberCond`. -/
lemma IsACPMF.fiberCond {Ω E : Type*} {P Q : PMF Ω} (h : IsACPMF P Q) (f : Ω → E) (y : E)
    (hyP : P.map f y ≠ 0) (hyQ : Q.map f y ≠ 0) :
    IsACPMF (P.fiberCond f y hyP) (Q.fiberCond f y hyQ) := by
  intro ω hω
  rw [PMF.fiberCond_apply, mul_eq_zero, ENNReal.inv_eq_zero] at hω
  have hind : (f ⁻¹' {y}).indicator Q ω = 0 := hω.resolve_right ((Q.map f).apply_ne_top y)
  rw [PMF.fiberCond_apply]
  by_cases hfy : f ω = y
  · rw [Set.indicator_of_mem hfy] at hind ⊢
    rw [h ω hind, zero_mul]
  · rw [Set.indicator_of_notMem hfy, zero_mul]

/-- Equivalence between `IsACPMF P Q` and measure-theoretic `P.toMeasure ≪ Q.toMeasure`. -/
theorem isACPMF_iff_toMeasure {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P Q : PMF Ω} : IsACPMF P Q ↔ P.toMeasure ≪ Q.toMeasure := by
  constructor
  · intro h
    refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
    rw [PMF.toMeasure_apply P hs, tsum_eq_zero_iff]
    rw [PMF.toMeasure_apply Q hs, tsum_eq_zero_iff] at hQs
    intro ω
    by_cases hω : ω ∈ s
    · have hQω := hQs ω
      rw [Set.indicator_of_mem hω] at hQω ⊢
      exact h ω hQω
    · simp [hω]
  · intro h ω hQ
    have hQm : Q.toMeasure {ω} = 0 := by
      rw [PMF.toMeasure_apply_singleton Q ω (measurableSet_singleton ω), hQ]
    have hPm : P.toMeasure {ω} = 0 := h hQm
    rwa [PMF.toMeasure_apply_singleton P ω (measurableSet_singleton ω)] at hPm

/-- Double conditioning identity (`lem:double_conditioning`):
`(P|_{Y = y})(x | z) = P(x | y, z)` whenever `P(y, z) ≠ 0`. -/
theorem fiberCond_map_cond_eq {Ω E₁ E₂ E₃ : Type*} (P : PMF Ω)
    (X : Ω → E₁) (Y : Ω → E₂) (Z : Ω → E₃) (y : E₂) (z : E₃)
    (hy : P.map Y y ≠ 0) (hz : (P.fiberCond Y y hy).map Z z ≠ 0)
    (hyz : P.map (fun ω ↦ (Y ω, Z ω)) (y, z) ≠ 0 :=
      (fiberCond_map_ne_zero_iff P Y Z y hy z).mp hz) :
    ((P.fiberCond Y y hy).fiberCond Z z hz).map X =
      (P.fiberCond (fun ω ↦ (Y ω, Z ω)) (y, z) hyz).map X := by
  rw [fiberCond_fiberCond P Y Z y z hy hz hyz]

/-- Probabilistic conditional independence propagates under fiber conditioning
(`lem:independence_propagates`). -/
theorem pIndepFun_fiberCond {Ω E₁ E₂ E₃ E₄ : Type*} (P : PMF Ω)
    (U : Ω → E₁) (V : Ω → E₂) (W : Ω → E₃) (Y : Ω → E₄)
    (h : PIndepFun P U V (fun ω ↦ (W ω, Y ω)))
    {q : E₄} (hq : P.map Y q ≠ 0) :
    PIndepFun (P.fiberCond Y q hq) U V W := by
  intro u v w
  have hqt : P.map Y q ≠ ⊤ := (P.map Y).apply_ne_top q
  have h1 := (fiberCond_map_mul_pair P Y (fun ω ↦ ((U ω, V ω), W ω)) q hq ((u, v), w)).trans
    (map_eq_of_preimage_eq P (g := fun ω ↦ ((U ω, V ω), (W ω, Y ω))) (a := (((u, v), w), q))
      (b := ((u, v), (w, q))) fun ω ↦ by simp only [Prod.ext_iff]; tauto)
  have h2 := fiberCond_map_mul_pair P Y W q hq w
  have h3 := (fiberCond_map_mul_pair P Y (fun ω ↦ (U ω, W ω)) q hq (u, w)).trans
    (map_eq_of_preimage_eq P (g := fun ω ↦ (U ω, (W ω, Y ω))) (a := ((u, w), q))
      (b := (u, (w, q))) fun ω ↦ by simp only [Prod.ext_iff]; tauto)
  have h4 := (fiberCond_map_mul_pair P Y (fun ω ↦ (V ω, W ω)) q hq (v, w)).trans
    (map_eq_of_preimage_eq P (g := fun ω ↦ (V ω, (W ω, Y ω))) (a := ((v, w), q))
      (b := (v, (w, q))) fun ω ↦ by simp only [Prod.ext_iff]; tauto)
  rw [← ENNReal.mul_right_inj (mul_ne_zero hq hq) (ENNReal.mul_ne_top hqt hqt)]
  calc (P.map Y q * P.map Y q) *
        ((P.fiberCond Y q hq).map (fun ω ↦ ((U ω, V ω), W ω)) ((u, v), w) *
          (P.fiberCond Y q hq).map W w)
    _ = ((P.fiberCond Y q hq).map (fun ω ↦ ((U ω, V ω), W ω)) ((u, v), w) * P.map Y q) *
          ((P.fiberCond Y q hq).map W w * P.map Y q) := by ac_rfl
    _ = P.map (fun ω ↦ ((U ω, V ω), (W ω, Y ω))) ((u, v), (w, q)) *
          P.map (fun ω ↦ (W ω, Y ω)) (w, q) := by rw [h1, h2]
    _ = P.map (fun ω ↦ (U ω, (W ω, Y ω))) (u, (w, q)) *
          P.map (fun ω ↦ (V ω, (W ω, Y ω))) (v, (w, q)) := h u v (w, q)
    _ = ((P.fiberCond Y q hq).map (fun ω ↦ (U ω, W ω)) (u, w) * P.map Y q) *
          ((P.fiberCond Y q hq).map (fun ω ↦ (V ω, W ω)) (v, w) * P.map Y q) := by rw [h3, h4]
    _ = (P.map Y q * P.map Y q) *
          ((P.fiberCond Y q hq).map (fun ω ↦ (U ω, W ω)) (u, w) *
            (P.fiberCond Y q hq).map (fun ω ↦ (V ω, W ω)) (v, w)) := by ac_rfl

/-- Equivalence-class version of `pIndepFun_fiberCond` (`lem:independence_propagates`). -/
theorem PIndep.fiberCond {Ω : Type*} {P : PMF Ω} {u v w y : RVClass Ω}
    (h : PIndep P u v (w * y)) {q : Quotient y.rel} (hq : P.map y.proj q ≠ 0) :
    PIndep (P.fiberCond y.proj q hq) u v w :=
  pIndepFun_fiberCond P u.proj v.proj w.proj y.proj
    ((pIndep_cond_mul_iff P u v w y).mp h) hq

/-- $P$-FCMI is stable under conditioning on `finsetProd x I` (`pro:fcmi_stable_conditioning`). -/
theorem IsPFCMI.fiberCond {Ω : Type*} {n qn : ℕ} {P : PMF Ω} {x : Fin n → RVClass Ω}
    {K : CondPartition n qn} (h : IsPFCMI P x K) (I : Finset (Fin n))
    {q : Quotient (finsetProd x I).rel} (hq : P.map (finsetProd x I).proj q ≠ 0) :
    IsPFCMI (P.fiberCond (finsetProd x I).proj q hq) x K := by
  classical
  rw [isPFCMI_iff, isFCMI_iff, isCondMutIndep_iff] at h ⊢
  intro i
  have hi := h i
  let I_i : Finset (Fin n) := I ∩ K.L i
  let L_rest : Finset (Fin n) := (Finset.univ.erase i).biUnion K.L
  let I_rest : Finset (Fin n) := I ∩ L_rest
  let I_J : Finset (Fin n) := I ∩ K.J
  have h_prod_rest : finsetProd (fun j ↦ finsetProd x (K.L j)) (Finset.univ.erase i) =
      finsetProd x L_rest := by
    rw [finsetProd_def]
    exact (finsetProd_biUnion isIdempotentElem_rvClass x (Finset.univ.erase i) K.L).symm
  have h_Ii : finsetProd x (K.L i) = finsetProd x (K.L i) * finsetProd x I_i :=
    (finsetProd_mul_eq_self_of_subset isIdempotentElem_rvClass x Finset.inter_subset_right).symm
  have h_Irest : finsetProd x L_rest = finsetProd x L_rest * finsetProd x I_rest :=
    (finsetProd_mul_eq_self_of_subset isIdempotentElem_rvClass x Finset.inter_subset_right).symm
  have h_IJ : finsetProd x K.J = finsetProd x K.J * finsetProd x I_J :=
    (finsetProd_mul_eq_self_of_subset isIdempotentElem_rvClass x Finset.inter_subset_right).symm
  rw [h_prod_rest] at hi
  nth_rw 1 [h_Ii] at hi
  nth_rw 1 [h_Irest] at hi
  nth_rw 1 [h_IJ] at hi
  have hsep := isSeparoid_pIndep P
  have hwu := hsep.weak_union_right (hsep.weak_union hi)
  have hI_split : I = I_i ∪ (I_rest ∪ I_J) := by
    ext v
    have hv := K.union_eq_univ ▸ Finset.mem_univ v
    simp only [I_i, I_rest, I_J, L_rest, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_erase] at hv ⊢
    refine ⟨fun hvI ↦ ?_, by rintro (h | h | h) <;> exact h.1⟩
    rcases hv with hvJ | ⟨j, hvj⟩
    · exact Or.inr (Or.inr ⟨hvI, hvJ⟩)
    · by_cases hj : j = i
      · exact Or.inl ⟨hvI, hj ▸ hvj⟩
      · exact Or.inr (Or.inl ⟨hvI, j, ⟨hj, trivial⟩, hvj⟩)
  have hy_eq : finsetProd x I = finsetProd x I_rest * (finsetProd x I_i * finsetProd x I_J) := by
    conv_lhs => rw [hI_split, finsetProd_union isIdempotentElem_rvClass,
      finsetProd_union isIdempotentElem_rvClass]
    ac_rfl
  have hcond : finsetProd x I_rest * (finsetProd x I_i * (finsetProd x K.J * finsetProd x I_J)) =
      finsetProd x K.J * finsetProd x I := by
    rw [hy_eq]; ac_rfl
  rw [hcond] at hwu
  rw [h_prod_rest]
  exact PIndep.fiberCond hwu hq

/-- $P$-Markov random fields are stable under conditioning (`cor:mrf_stable_conditioning`). -/
theorem IsPMRF.fiberCond {Ω : Type*} {n : ℕ} {P : PMF Ω} {G : SimpleGraph (Fin n)}
    {x : Fin n → RVClass Ω} (h : IsPMRF P G x) (I : Finset (Fin n))
    {q : Quotient (finsetProd x I).rel} (hq : P.map (finsetProd x I).proj q ≠ 0) :
    IsPMRF (P.fiberCond (finsetProd x I).proj q hq) G x := by
  rw [isPMRF_iff_cutset_fcmi] at h ⊢
  intro U hU
  exact (h U hU).fiberCond I hq

/-- $P$-Markov chains are stable under conditioning. -/
theorem IsPMarkovChain.fiberCond {Ω : Type*} {n : ℕ} {P : PMF Ω} {x : Fin n → RVClass Ω}
    (h : IsPMarkovChain P x) (I : Finset (Fin n))
    {q : Quotient (finsetProd x I).rel} (hq : P.map (finsetProd x I).proj q ≠ 0) :
    IsPMarkovChain (P.fiberCond (finsetProd x I).proj q hq) x := by
  rw [isPMarkovChain_iff_isPMRF] at h ⊢
  exact h.fiberCond I hq

/-- Equal one-step transition laws along a Markov chain `x` for `P ≪ Q`
(`pro:conditionals_still_same_propagates`). -/
def IsEqualTransitions {Ω : Type*} {n : ℕ} (x : Fin n → RVClass Ω) (P Q : PMF Ω) : Prop :=
  IsACPMF P Q ∧ IsPMarkovChain P x ∧ IsPMarkovChain Q x ∧
    ∀ (i : Fin n) (hi : 1 ≤ i.val) (a : Quotient (x ⟨i.val - 1, by omega⟩).rel)
      (haP : P.map (x ⟨i.val - 1, by omega⟩).proj a ≠ 0)
      (haQ : Q.map (x ⟨i.val - 1, by omega⟩).proj a ≠ 0),
      (P.fiberCond (x ⟨i.val - 1, by omega⟩).proj a haP).map (x i).proj =
        (Q.fiberCond (x ⟨i.val - 1, by omega⟩).proj a haQ).map (x i).proj

/-- Definitional equality for `IsEqualTransitions`. -/
lemma isEqualTransitions_def {Ω : Type*} {n : ℕ} (x : Fin n → RVClass Ω) (P Q : PMF Ω) :
    IsEqualTransitions x P Q =
      (IsACPMF P Q ∧ IsPMarkovChain P x ∧ IsPMarkovChain Q x ∧
        ∀ (i : Fin n) (hi : 1 ≤ i.val) (a : Quotient (x ⟨i.val - 1, by omega⟩).rel)
          (haP : P.map (x ⟨i.val - 1, by omega⟩).proj a ≠ 0)
          (haQ : Q.map (x ⟨i.val - 1, by omega⟩).proj a ≠ 0),
          (P.fiberCond (x ⟨i.val - 1, by omega⟩).proj a haP).map (x i).proj =
            (Q.fiberCond (x ⟨i.val - 1, by omega⟩).proj a haQ).map (x i).proj) := rfl

/-- Characterization of `IsEqualTransitions`. -/
@[simp, grind =] lemma isEqualTransitions_iff {Ω : Type*} {n : ℕ} {x : Fin n → RVClass Ω}
    {P Q : PMF Ω} :
    IsEqualTransitions x P Q ↔
      IsACPMF P Q ∧ IsPMarkovChain P x ∧ IsPMarkovChain Q x ∧
        ∀ (i : Fin n) (hi : 1 ≤ i.val) (a : Quotient (x ⟨i.val - 1, by omega⟩).rel)
          (haP : P.map (x ⟨i.val - 1, by omega⟩).proj a ≠ 0)
          (haQ : Q.map (x ⟨i.val - 1, by omega⟩).proj a ≠ 0),
          (P.fiberCond (x ⟨i.val - 1, by omega⟩).proj a haP).map (x i).proj =
            (Q.fiberCond (x ⟨i.val - 1, by omega⟩).proj a haQ).map (x i).proj := Iff.rfl

private lemma fiberCond_map_eq_iff_ofFun {Ω E₁ E₂ : Type*} [Finite E₁] [Finite E₂]
    (P Q : PMF Ω) (X : Ω → E₁) (Y : Ω → E₂) :
    (∀ (a : Quotient (RVClass.ofFun X).rel)
        (haP : P.map (RVClass.ofFun X).proj a ≠ 0)
        (haQ : Q.map (RVClass.ofFun X).proj a ≠ 0),
        (P.fiberCond (RVClass.ofFun X).proj a haP).map (RVClass.ofFun Y).proj =
          (Q.fiberCond (RVClass.ofFun X).proj a haQ).map (RVClass.ofFun Y).proj) ↔
      (∀ (a : E₁) (haP : P.map X a ≠ 0) (haQ : Q.map X a ≠ 0),
        (P.fiberCond X a haP).map Y = (Q.fiberCond X a haQ).map Y) := by
  let rX := RVClass.ofFun X
  let rY := RVClass.ofFun Y
  let liftX : Quotient rX.rel → E₁ := Quotient.lift X fun _ _ h ↦ h
  let liftY : Quotient rY.rel → E₂ := Quotient.lift Y fun _ _ h ↦ h
  have hliftY_inj : Function.Injective liftY := Quotient.ind₂ fun _ _ h ↦ Quotient.sound h
  have hY_comp : Y = liftY ∘ rY.proj := funext fun _ ↦ rfl
  constructor
  · intro h a haP haQ
    obtain ⟨ω₀, hω₀⟩ : ∃ ω, X ω = a := by
      by_contra hnone
      exact haP (map_eq_zero_of_not_mem_range P X hnone)
    subst hω₀
    have haP' : P.map rX.proj (rX.proj ω₀) ≠ 0 := by
      rw [map_eq_of_preimage_eq P (f := rX.proj) (g := X) (a := rX.proj ω₀) (b := X ω₀)
        fun ω ↦ Quotient.eq (r := rX.rel)]
      exact haP
    have haQ' : Q.map rX.proj (rX.proj ω₀) ≠ 0 := by
      rw [map_eq_of_preimage_eq Q (f := rX.proj) (g := X) (a := rX.proj ω₀) (b := X ω₀)
        fun ω ↦ Quotient.eq (r := rX.rel)]
      exact haQ
    have hP_fib : P.fiberCond X (X ω₀) haP = P.fiberCond rX.proj (rX.proj ω₀) haP' :=
      fiberCond_eq_of_preimage_eq P (fun ω ↦ (Quotient.eq (r := rX.rel)).symm) haP haP'
    have hQ_fib : Q.fiberCond X (X ω₀) haQ = Q.fiberCond rX.proj (rX.proj ω₀) haQ' :=
      fiberCond_eq_of_preimage_eq Q (fun ω ↦ (Quotient.eq (r := rX.rel)).symm) haQ haQ'
    rw [hP_fib, hQ_fib, hY_comp, ← PMF.map_comp, ← PMF.map_comp]
    exact congrArg (PMF.map liftY) (h (rX.proj ω₀) haP' haQ')
  · intro h a haP haQ
    have hiff_a : ∀ ω, rX.proj ω = a ↔ X ω = liftX a := fun ω ↦ by
      obtain ⟨ω₀, rfl⟩ := Quotient.exists_rep a
      exact Quotient.eq (r := rX.rel)
    have haP' : P.map X (liftX a) ≠ 0 := by rwa [← map_eq_of_preimage_eq P hiff_a]
    have haQ' : Q.map X (liftX a) ≠ 0 := by rwa [← map_eq_of_preimage_eq Q hiff_a]
    have hP_fib : P.fiberCond rX.proj a haP = P.fiberCond X (liftX a) haP' :=
      fiberCond_eq_of_preimage_eq P hiff_a haP haP'
    have hQ_fib : Q.fiberCond rX.proj a haQ = Q.fiberCond X (liftX a) haQ' :=
      fiberCond_eq_of_preimage_eq Q hiff_a haQ haQ'
    refine map_eq_of_map_comp_injective hliftY_inj ?_
    rw [← hY_comp, hP_fib, hQ_fib]
    exact h (liftX a) haP' haQ'

/-- Representative-level characterization of `IsEqualTransitions`. -/
theorem isEqualTransitions_ofFun_iff {Ω : Type*} {n : ℕ} {E : Fin n → Type*}
    [∀ i, Finite (E i)] (X : ∀ i : Fin n, Ω → E i) (P Q : PMF Ω) :
    IsEqualTransitions (fun i ↦ RVClass.ofFun (X i)) P Q ↔
      IsACPMF P Q ∧
        IsPMarkovChain P (fun i ↦ RVClass.ofFun (X i)) ∧
        IsPMarkovChain Q (fun i ↦ RVClass.ofFun (X i)) ∧
        ∀ (i : Fin n) (hi : 1 ≤ i.val) (a : E ⟨i.val - 1, by omega⟩)
          (haP : P.map (X ⟨i.val - 1, by omega⟩) a ≠ 0)
          (haQ : Q.map (X ⟨i.val - 1, by omega⟩) a ≠ 0),
          (P.fiberCond (X ⟨i.val - 1, by omega⟩) a haP).map (X i) =
            (Q.fiberCond (X ⟨i.val - 1, by omega⟩) a haQ).map (X i) := by
  rw [isEqualTransitions_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  exact forall₂_congr fun i _ ↦
    fiberCond_map_eq_iff_ofFun P Q (X ⟨i.val - 1, by omega⟩) (X i)

private lemma markovChain_future_past_triple {Ω : Type*} {n : ℕ} {P : PMF Ω}
    {x : Fin n → RVClass Ω} (hP : IsPMarkovChain P x)
    (i j : Fin n) (hij : j < i) :
    PIndep P (finsetProd x (Finset.univ.filter fun k : Fin n ↦ i.val < k.val)) (x j) (x i) := by
  have h3 := (isSeparoidMarkovChain_iff_forall_three (isSeparoid_pIndep P) x).mp hP i
  have h_ind : PIndep P (finsetProd x (Finset.univ.filter (i < ·)))
      (finsetProd x (Finset.univ.filter (· < i))) (x i) :=
    (isSeparoidMarkovChain_three_iff (isSeparoid_pIndep P) _ _ _).mp h3
  have hfilt : Finset.univ.filter (i < ·) = Finset.univ.filter fun k : Fin n ↦ i.val < k.val := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  rw [hfilt] at h_ind
  exact h_ind.mono_right (rvLE_finsetProd_mem x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))

private lemma markovChain_step_indep {Ω : Type*} {n : ℕ} {P : PMF Ω}
    {x : Fin n → RVClass Ω} (hP : IsPMarkovChain P x)
    (i : Fin n) (hi : 1 ≤ i.val)
    {I_minus I_plus : Finset (Fin n)}
    (hminus : I_minus ⊆ Finset.univ.filter fun k : Fin n ↦ k.val < i.val)
    (hplus : I_plus ⊆ Finset.univ.filter fun k : Fin n ↦ i.val < k.val) :
    PIndep P (x i) (finsetProd x I_minus)
      (x ⟨i.val - 1, by omega⟩ * finsetProd x I_plus) := by
  let i_prev : Fin n := ⟨i.val - 1, by omega⟩
  have h3 := (isSeparoidMarkovChain_iff_forall_three (isSeparoid_pIndep P) x).mp hP i_prev
  have h_ind : PIndep P (finsetProd x (Finset.univ.filter (i_prev < ·)))
      (finsetProd x (Finset.univ.filter (· < i_prev))) (x i_prev) :=
    (isSeparoidMarkovChain_three_iff (isSeparoid_pIndep P) _ _ _).mp h3
  have hi_nmem : i ∉ I_plus := fun hm ↦ (Finset.mem_filter.mp (hplus hm)).2.ne rfl
  have hsub_fut : insert i I_plus ⊆ Finset.univ.filter (i_prev < ·) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hkP
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [i_prev]; omega)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.lt_def.mpr (by have := (Finset.mem_filter.mp (hplus hkP)).2; dsimp [i_prev]; omega)⟩
  have h_fut_le : rvLE (x i * finsetProd x I_plus)
      (finsetProd x (Finset.univ.filter (i_prev < ·))) := by
    rw [← finsetProd_insert x hi_nmem, rvLE_def, mul_comm,
      finsetProd_mul_eq_self_of_subset isIdempotentElem_rvClass x hsub_fut]
  have h_step1 := (isSeparoid_pIndep P).weak_union (h_ind.mono_left h_fut_le)
  have h_step2 := ((isSeparoid_pIndep P).indep_iff_mul_cond isIdempotentElem_rvClass _ _ _).mp
    h_step1
  have h_right_sub : I_minus ⊆ insert i_prev (Finset.univ.filter (· < i_prev)) := by
    intro k hk
    have hki : k.val < i.val := (Finset.mem_filter.mp (hminus hk)).2
    rcases eq_or_lt_of_le (show k.val ≤ i_prev.val by dsimp [i_prev]; omega) with heq | hlt
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext heq))
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hlt⟩)
  have hiprev_nmem : i_prev ∉ Finset.univ.filter (· < i_prev) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
  have h_rhs_le : rvLE (finsetProd x I_minus)
      (finsetProd x (Finset.univ.filter (· < i_prev)) * (finsetProd x I_plus * x i_prev)) := by
    have h1 : rvLE (finsetProd x I_minus)
        (finsetProd x (insert i_prev (Finset.univ.filter (· < i_prev)))) := by
      rw [rvLE_def, mul_comm, finsetProd_mul_eq_self_of_subset isIdempotentElem_rvClass x
        h_right_sub]
    rw [finsetProd_insert x hiprev_nmem] at h1
    refine rvLE_trans h1 ?_
    rw [rvLE_def]
    calc (x i_prev * finsetProd x (Finset.univ.filter (· < i_prev))) *
          (finsetProd x (Finset.univ.filter (· < i_prev)) * (finsetProd x I_plus * x i_prev))
      _ = (x i_prev * x i_prev) *
            (finsetProd x (Finset.univ.filter (· < i_prev)) *
              finsetProd x (Finset.univ.filter (· < i_prev))) * finsetProd x I_plus := by ac_rfl
      _ = x i_prev * finsetProd x (Finset.univ.filter (· < i_prev)) * finsetProd x I_plus := by
          rw [(isIdempotentElem_rvClass _).eq, (isIdempotentElem_rvClass _).eq]
      _ = finsetProd x (Finset.univ.filter (· < i_prev)) * (finsetProd x I_plus * x i_prev) := by
          ac_rfl
  have h_res := (h_step2.mono_left (rvLE_mul_left _ _)).mono_right h_rhs_le
  rwa [mul_comm (finsetProd x I_plus)] at h_res

private lemma equalTransitions_tail_map_eq {Ω : Type*} {n : ℕ} {x : Fin n → RVClass Ω}
    {P Q : PMF Ω} (h : IsEqualTransitions x P Q) :
    ∀ (d : ℕ) (i : Fin n) (_ : n - (i.val + 1) = d) (b : Quotient (x i).rel)
      (hbP : P.map (x i).proj b ≠ 0) (hbQ : Q.map (x i).proj b ≠ 0),
      (P.fiberCond (x i).proj b hbP).map
          (fun ω (k : {m : Fin n // i.val < m.val}) ↦ (x k.1).proj ω) =
        (Q.fiberCond (x i).proj b hbQ).map
          (fun ω (k : {m : Fin n // i.val < m.val}) ↦ (x k.1).proj ω) := by
  intro d
  induction d with
  | zero =>
    intro i hd b hbP hbQ
    have h_empty : IsEmpty {m : Fin n // i.val < m.val} := ⟨fun ⟨m, hm⟩ ↦ by omega⟩
    have h_one : ∀ (R : PMF Ω) (v : ∀ k : {m : Fin n // i.val < m.val}, Quotient (x k.1).rel),
        R.map (fun ω (k : {m : Fin n // i.val < m.val}) ↦ (x k.1).proj ω) v = 1 := fun R v ↦ by
      classical
      rw [PMF.map_apply]
      refine (tsum_congr fun ω ↦ ?_).trans R.tsum_coe
      have heq : v = fun k : {m : Fin n // i.val < m.val} ↦ (x k.1).proj ω := Subsingleton.elim _ _
      simp [heq]
    ext v
    rw [h_one, h_one]
  | succ d ih =>
    intro i hd b hbP hbQ
    let j : Fin n := ⟨i.val + 1, by omega⟩
    have hij : i.val < j.val := Nat.lt_succ_self i.val
    have hj_step : 1 ≤ j.val := Nat.succ_le_succ (Nat.zero_le i.val)
    have hj_prev : (⟨j.val - 1, by omega⟩ : Fin n) = i := Fin.ext rfl
    have hd' : n - (j.val + 1) = d := by dsimp only [j]; omega
    let P_b := P.fiberCond (x i).proj b hbP
    let Q_b := Q.fiberCond (x i).proj b hbQ
    have h_step_eq : P_b.map (x j).proj = Q_b.map (x j).proj := by
      have htr := h.2.2.2 j hj_step
      rw [hj_prev] at htr
      exact htr b hbP hbQ
    let tail_i := fun ω (k : {m : Fin n // i.val < m.val}) ↦ (x k.1).proj ω
    let tail_j := fun ω (k : {m : Fin n // j.val < m.val}) ↦ (x k.1).proj ω
    ext v
    let v0 : Quotient (x j).rel := v ⟨j, hij⟩
    let v_tail : ∀ k : {m : Fin n // j.val < m.val}, Quotient (x k.1).rel :=
      fun k ↦ v ⟨k.1, hij.trans k.2⟩
    have hiff_tail : ∀ ω, tail_i ω = v ↔ ((x j).proj ω, tail_j ω) = (v0, v_tail) := fun ω ↦ by
      constructor
      · intro hω
        refine Prod.ext (congrFun hω ⟨j, hij⟩) (funext fun k ↦ congrFun hω ⟨k.1, hij.trans k.2⟩)
      · intro hω
        obtain ⟨h0, ht⟩ := Prod.ext_iff.mp hω
        funext k
        by_cases hkj : k.1 = j
        · have hk : k = ⟨j, hij⟩ := Subtype.ext hkj
          rw [hk]
          exact h0
        · have hlt : j.val < k.1.val :=
            Nat.lt_of_le_of_ne k.2 (fun heq ↦ hkj (Fin.ext heq.symm))
          exact congrFun ht ⟨k.1, hlt⟩
    rw [map_eq_of_preimage_eq P_b hiff_tail, map_eq_of_preimage_eq Q_b hiff_tail]
    by_cases hv0 : P_b.map (x j).proj v0 = 0
    · have hv0Q : Q_b.map (x j).proj v0 = 0 := by rw [← h_step_eq, hv0]
      rw [map_pair_eq_zero_left hv0 v_tail, map_pair_eq_zero_left hv0Q v_tail]
    · have hv0Q : Q_b.map (x j).proj v0 ≠ 0 := by rwa [← h_step_eq]
      have hijP : P.map (fun ω ↦ ((x i).proj ω, (x j).proj ω)) (b, v0) ≠ 0 :=
        (fiberCond_map_ne_zero_iff P (x i).proj (x j).proj b hbP v0).mp hv0
      have hijQ : Q.map (fun ω ↦ ((x i).proj ω, (x j).proj ω)) (b, v0) ≠ 0 :=
        (fiberCond_map_ne_zero_iff Q (x i).proj (x j).proj b hbQ v0).mp hv0Q
      have hv0P' : P.map (x j).proj v0 ≠ 0 := map_pair_ne_zero_right hijP
      have hv0Q' : Q.map (x j).proj v0 ≠ 0 := map_pair_ne_zero_right hijQ
      have h_lhs : P_b.map (fun ω ↦ ((x j).proj ω, tail_j ω)) (v0, v_tail) =
          (P_b.fiberCond (x j).proj v0 hv0).map tail_j v_tail * P_b.map (x j).proj v0 := by
        rw [fiberCond_map_apply P_b (x j).proj tail_j v0 hv0 v_tail,
          ENNReal.div_mul_cancel hv0 ((P_b.map _).apply_ne_top _)]
      have h_rhs : Q_b.map (fun ω ↦ ((x j).proj ω, tail_j ω)) (v0, v_tail) =
          (Q_b.fiberCond (x j).proj v0 hv0Q).map tail_j v_tail * Q_b.map (x j).proj v0 := by
        rw [fiberCond_map_apply Q_b (x j).proj tail_j v0 hv0Q v_tail,
          ENNReal.div_mul_cancel hv0Q ((Q_b.map _).apply_ne_top _)]
      rw [h_lhs, h_rhs, h_step_eq]
      congr 1
      have h_tail_fin : Finite (∀ k : {m : Fin n // j.val < m.val}, Quotient (x k.1).rel) := by
        have _ : ∀ k : {m : Fin n // j.val < m.val}, Finite (Quotient (x k.1).rel) :=
          fun k ↦ (x k.1).finite_quot
        exact Pi.finite
      have h_tail_le : rvLE (@RVClass.ofFun _ _ h_tail_fin tail_j)
          (finsetProd x (Finset.univ.filter fun k : Fin n ↦ j.val < k.val)) := by
        rw [rvLE_iff_rel_le, RVClass.ofFun_rel]
        intro ω₁ ω₂ hrel
        funext k
        exact Quotient.sound ((rvLE_iff_rel_le.mp (rvLE_finsetProd_mem x
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩))) hrel)
      have _ := (x i).finite_quot
      have _ := (x j).finite_quot
      have h_ind_R : ∀ {R : PMF Ω}, IsPMarkovChain R x →
          PIndepFun R tail_j (x i).proj (x j).proj := fun {R} hR ↦ by
        have hm := (markovChain_future_past_triple hR j i (Fin.lt_def.mpr hij)).mono_left h_tail_le
        rw [← RVClass.ofFun_proj (x i), ← RVClass.ofFun_proj (x j)] at hm
        exact (pIndep_ofFun_iff R tail_j (x i).proj (x j).proj).mp hm
      have h_drop_P := (pIndepFun_iff_fiberCond_eq P _ _ _).mp (h_ind_R h.2.1)
        b v0 hijP hv0P' v_tail
      have h_drop_Q := (pIndepFun_iff_fiberCond_eq Q _ _ _).mp (h_ind_R h.2.2.1)
        b v0 hijQ hv0Q' v_tail
      rw [fiberCond_fiberCond P (x i).proj (x j).proj b v0 hbP hv0 hijP,
        fiberCond_fiberCond Q (x i).proj (x j).proj b v0 hbQ hv0Q hijQ, h_drop_P, h_drop_Q]
      exact congrArg (fun p : PMF _ ↦ p v_tail) (ih j hd' v0 hv0P' hv0Q')

/-- Equal one-step transitions along a Markov chain are preserved under conditioning on
`finsetProd x I` (`pro:conditionals_still_same_propagates`). -/
theorem IsEqualTransitions.fiberCond {Ω : Type*} {n : ℕ} {x : Fin n → RVClass Ω}
    {P Q : PMF Ω} (h : IsEqualTransitions x P Q) (I : Finset (Fin n))
    {q : Quotient (finsetProd x I).rel}
    (hqP : P.map (finsetProd x I).proj q ≠ 0)
    (hqQ : Q.map (finsetProd x I).proj q ≠ 0 := h.1.map_ne_zero _ _ hqP) :
    IsEqualTransitions x (P.fiberCond (finsetProd x I).proj q hqP)
      (Q.fiberCond (finsetProd x I).proj q hqQ) := by
  refine ⟨h.1.fiberCond _ q hqP hqQ, h.2.1.fiberCond I hqP, h.2.2.1.fiberCond I hqQ, ?_⟩
  intro i hi a haP' haQ'
  let i_prev : Fin n := ⟨i.val - 1, by omega⟩
  let y := finsetProd x I
  obtain ⟨ω₀, hω₀⟩ := Quotient.exists_rep q
  by_cases hiI : i ∈ I
  · have hle : y.rel ≤ (x i).rel := rvLE_iff_rel_le.mp (rvLE_finsetProd_mem x hiI)
    have h_const : ∀ {R : PMF Ω} (hqR : R.map y.proj q ≠ 0)
        (haR : (R.fiberCond y.proj q hqR).map (x i_prev).proj a ≠ 0),
        ∀ ω, ((R.fiberCond y.proj q hqR).fiberCond (x i_prev).proj a haR) ω ≠ 0 →
          (x i).proj ω = (x i).proj ω₀ := by
      intro R hqR haR ω hω
      rw [PMF.fiberCond_apply, mul_ne_zero_iff] at hω
      have hR'ω : R.fiberCond y.proj q hqR ω ≠ 0 := fun h0 ↦
        hω.1 (Set.indicator_apply_eq_zero.mpr fun _ ↦ h0)
      have hy_eq : y.proj ω = y.proj ω₀ := by
        rw [show y.proj ω₀ = q from hω₀]
        by_contra hne
        exact hR'ω (by rw [PMF.fiberCond_apply, Set.indicator_of_notMem hne, zero_mul])
      exact Quotient.sound (hle (Quotient.exact hy_eq))
    rw [map_eq_pure_of_const_on_support _ ((x i).proj ω₀) (h_const hqP haP'),
      map_eq_pure_of_const_on_support _ ((x i).proj ω₀) (h_const hqQ haQ')]
  · let I_minus := I.filter fun k : Fin n ↦ k.val < i.val
    let I_plus := I.filter fun k : Fin n ↦ i.val < k.val
    have hI_split : I = I_minus ∪ I_plus := by
      ext k
      simp only [I_minus, I_plus, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hk ↦ ?_, fun hk ↦ hk.elim And.left And.left⟩
      rcases lt_or_gt_of_ne (fun heq : k.val = i.val ↦ hiI (Fin.ext heq ▸ hk)) with hlt | hgt
      · exact Or.inl ⟨hk, hlt⟩
      · exact Or.inr ⟨hk, hgt⟩
    let y_minus := finsetProd x I_minus
    let y_plus := finsetProd x I_plus
    have hy_eq : y = y_minus * y_plus := by
      dsimp only [y, y_minus, y_plus]
      rw [hI_split, finsetProd_union isIdempotentElem_rvClass]
    let q_minus := y_minus.proj ω₀
    let q_plus := y_plus.proj ω₀
    have hiff_y : ∀ ω, y.proj ω = q ↔ (y_minus.proj ω, y_plus.proj ω) = (q_minus, q_plus) :=
      fun ω ↦ by
        have h1 : y.proj ω = ⟦ω₀⟧ ↔ y.rel ω ω₀ := Quotient.eq
        rw [← hω₀, h1, hy_eq, rvClass_rel_mul, Setoid.inf_def, Prod.ext_iff]
        exact and_congr (Quotient.eq (r := y_minus.rel)).symm
          (Quotient.eq (r := y_plus.rel)).symm
    have hq'_P : P.map (fun ω ↦ (y_minus.proj ω, y_plus.proj ω)) (q_minus, q_plus) ≠ 0 := by
      rwa [← map_eq_of_preimage_eq P hiff_y]
    have hq'_Q : Q.map (fun ω ↦ (y_minus.proj ω, y_plus.proj ω)) (q_minus, q_plus) ≠ 0 := by
      rwa [← map_eq_of_preimage_eq Q hiff_y]
    have hiff_ord : ∀ ω, ((y_minus.proj ω, y_plus.proj ω), (x i_prev).proj ω) =
        ((q_minus, q_plus), a) ↔
        (y_minus.proj ω, ((x i_prev).proj ω, y_plus.proj ω)) = (q_minus, (a, q_plus)) :=
      fun ω ↦ by simp only [Prod.ext_iff]; tauto
    have h_nz : ∀ {R : PMF Ω} (hqR : R.map y.proj q ≠ 0)
        (haR' : (R.fiberCond y.proj q hqR).map (x i_prev).proj a ≠ 0)
        (hq'_R : R.map (fun ω ↦ (y_minus.proj ω, y_plus.proj ω)) (q_minus, q_plus) ≠ 0),
        R.map (fun ω ↦ ((x i_prev).proj ω, y_plus.proj ω)) (a, q_plus) ≠ 0 :=
      fun {R} hqR haR' hq'_R ↦ by
        have hR'_eq := fiberCond_eq_of_preimage_eq R hiff_y hqR hq'_R
        have haR'' : (R.fiberCond (fun ω ↦ (y_minus.proj ω, y_plus.proj ω)) (q_minus, q_plus)
            hq'_R).map (x i_prev).proj a ≠ 0 := by rwa [← hR'_eq]
        have haqy_R := (fiberCond_map_ne_zero_iff R _ _ _ hq'_R a).mp haR''
        have ha_ord_R : R.map (fun ω ↦ (y_minus.proj ω, ((x i_prev).proj ω, y_plus.proj ω)))
            (q_minus, (a, q_plus)) ≠ 0 := by rwa [← map_eq_of_preimage_eq R hiff_ord]
        exact map_pair_ne_zero_right ha_ord_R
    have haqp_P := h_nz hqP haP' hq'_P
    have haqp_Q := h_nz hqQ haQ' hq'_Q
    have ha_P : P.map (x i_prev).proj a ≠ 0 := map_pair_ne_zero_left haqp_P
    have ha_Q : Q.map (x i_prev).proj a ≠ 0 := map_pair_ne_zero_left haqp_Q
    have hind_step : ∀ {R : PMF Ω}, IsPMarkovChain R x →
        PIndepFun R (x i).proj y_minus.proj (fun ω ↦ ((x i_prev).proj ω, y_plus.proj ω)) :=
      fun {R} hR ↦ by
        have hm := markovChain_step_indep hR i hi
          (Finset.filter_subset_filter (fun k : Fin n ↦ k.val < i.val) (Finset.subset_univ I))
          (Finset.filter_subset_filter (fun k : Fin n ↦ i.val < k.val) (Finset.subset_univ I))
        exact (pIndep_cond_mul_iff R (x i) y_minus (x i_prev) y_plus).mp hm
    have hdrop : ∀ {R : PMF Ω} (hR : IsPMarkovChain R x) (hqR : R.map y.proj q ≠ 0)
        (haR' : (R.fiberCond y.proj q hqR).map (x i_prev).proj a ≠ 0)
        (hq'_R : R.map (fun ω ↦ (y_minus.proj ω, y_plus.proj ω)) (q_minus, q_plus) ≠ 0)
        (haqp_R : R.map (fun ω ↦ ((x i_prev).proj ω, y_plus.proj ω)) (a, q_plus) ≠ 0),
        ((R.fiberCond y.proj q hqR).fiberCond (x i_prev).proj a haR').map (x i).proj =
          (R.fiberCond (fun ω ↦ ((x i_prev).proj ω, y_plus.proj ω)) (a, q_plus) haqp_R).map
            (x i).proj := fun {R} hR hqR haR' hq'_R haqp_R ↦ by
      have hR'_eq := fiberCond_eq_of_preimage_eq R hiff_y hqR hq'_R
      have haR'' : (R.fiberCond (fun ω ↦ (y_minus.proj ω, y_plus.proj ω)) (q_minus, q_plus)
          hq'_R).map (x i_prev).proj a ≠ 0 := by rwa [← hR'_eq]
      have haqy_R := (fiberCond_map_ne_zero_iff R _ _ _ hq'_R a).mp haR''
      have ha_ord_R : R.map (fun ω ↦ (y_minus.proj ω, ((x i_prev).proj ω, y_plus.proj ω)))
          (q_minus, (a, q_plus)) ≠ 0 := by rwa [← map_eq_of_preimage_eq R hiff_ord]
      have h1 : (R.fiberCond y.proj q hqR).fiberCond (x i_prev).proj a haR' =
          (R.fiberCond (fun ω ↦ (y_minus.proj ω, y_plus.proj ω)) (q_minus, q_plus)
            hq'_R).fiberCond (x i_prev).proj a haR'' := by congr 1
      rw [h1, fiberCond_fiberCond R _ _ _ _ hq'_R haR'' haqy_R,
        fiberCond_eq_of_preimage_eq R hiff_ord haqy_R ha_ord_R]
      ext b
      exact (pIndepFun_iff_fiberCond_eq R _ _ _).mp (hind_step hR) q_minus (a, q_plus) ha_ord_R
        haqp_R b
    rw [hdrop h.2.1 hqP haP' hq'_P haqp_P, hdrop h.2.2.1 hqQ haQ' hq'_Q haqp_Q]
    let P_a := P.fiberCond (x i_prev).proj a ha_P
    let Q_a := Q.fiberCond (x i_prev).proj a ha_Q
    have hqp_Pa : P_a.map y_plus.proj q_plus ≠ 0 :=
      (fiberCond_map_ne_zero_iff P (x i_prev).proj y_plus.proj a ha_P q_plus).mpr haqp_P
    have hqp_Qa : Q_a.map y_plus.proj q_plus ≠ 0 :=
      (fiberCond_map_ne_zero_iff Q (x i_prev).proj y_plus.proj a ha_Q q_plus).mpr haqp_Q
    rw [← fiberCond_fiberCond P (x i_prev).proj y_plus.proj a q_plus ha_P hqp_Pa haqp_P,
      ← fiberCond_fiberCond Q (x i_prev).proj y_plus.proj a q_plus ha_Q hqp_Qa haqp_Q]
    have h_joint_eq : ∀ b' : Quotient (x i).rel,
        P_a.map (fun ω ↦ ((x i).proj ω, y_plus.proj ω)) (b', q_plus) =
          Q_a.map (fun ω ↦ ((x i).proj ω, y_plus.proj ω)) (b', q_plus) := by
      intro b'
      have h_step_b' := congrArg (fun p : PMF _ ↦ p b') (h.2.2.2 i hi a ha_P ha_Q)
      by_cases hb'0 : P_a.map (x i).proj b' = 0
      · have hb'0Q : Q_a.map (x i).proj b' = 0 := by rw [← h_step_b', hb'0]
        rw [map_pair_eq_zero_left hb'0 q_plus, map_pair_eq_zero_left hb'0Q q_plus]
      · have hb'0Q : Q_a.map (x i).proj b' ≠ 0 := by rwa [← h_step_b']
        have hib'P : P.map (fun ω ↦ ((x i_prev).proj ω, (x i).proj ω)) (a, b') ≠ 0 :=
          (fiberCond_map_ne_zero_iff P (x i_prev).proj (x i).proj a ha_P b').mp hb'0
        have hib'Q : Q.map (fun ω ↦ ((x i_prev).proj ω, (x i).proj ω)) (a, b') ≠ 0 :=
          (fiberCond_map_ne_zero_iff Q (x i_prev).proj (x i).proj a ha_Q b').mp hb'0Q
        have hb'P : P.map (x i).proj b' ≠ 0 := map_pair_ne_zero_right hib'P
        have hb'Q : Q.map (x i).proj b' ≠ 0 := map_pair_ne_zero_right hib'Q
        have hP_num : P_a.map (fun ω ↦ ((x i).proj ω, y_plus.proj ω)) (b', q_plus) =
            (P_a.fiberCond (x i).proj b' hb'0).map y_plus.proj q_plus * P_a.map (x i).proj b' := by
          rw [fiberCond_map_apply P_a (x i).proj y_plus.proj b' hb'0 q_plus,
            ENNReal.div_mul_cancel hb'0 ((P_a.map _).apply_ne_top _)]
        have hQ_num : Q_a.map (fun ω ↦ ((x i).proj ω, y_plus.proj ω)) (b', q_plus) =
            (Q_a.fiberCond (x i).proj b' hb'0Q).map y_plus.proj q_plus * Q_a.map (x i).proj b' := by
          rw [fiberCond_map_apply Q_a (x i).proj y_plus.proj b' hb'0Q q_plus,
            ENNReal.div_mul_cancel hb'0Q ((Q_a.map _).apply_ne_top _)]
        rw [hP_num, hQ_num, h_step_b']
        congr 1
        rw [fiberCond_fiberCond P (x i_prev).proj (x i).proj a b' ha_P hb'0 hib'P,
          fiberCond_fiberCond Q (x i_prev).proj (x i).proj a b' ha_Q hb'0Q hib'Q]
        have hiprev_lt : i_prev < i := Fin.lt_def.mpr (by dsimp [i_prev]; omega)
        have _ := (x i_prev).finite_quot
        have _ := (x i).finite_quot
        have _ := y_plus.finite_quot
        have hind_y : ∀ {R : PMF Ω}, IsPMarkovChain R x →
            PIndepFun R y_plus.proj (x i_prev).proj (x i).proj := fun {R} hR ↦ by
          have hm := (markovChain_future_past_triple hR i i_prev hiprev_lt).mono_left
            (by rw [rvLE_def, mul_comm, finsetProd_mul_eq_self_of_subset isIdempotentElem_rvClass x
              (Finset.filter_subset_filter (fun k : Fin n ↦ i.val < k.val) (Finset.subset_univ I))])
          change PIndep R y_plus (x i_prev) (x i) at hm
          rw [← RVClass.ofFun_proj (x i_prev), ← RVClass.ofFun_proj (x i),
            ← RVClass.ofFun_proj y_plus] at hm
          exact (pIndep_ofFun_iff R y_plus.proj (x i_prev).proj (x i).proj).mp hm
        rw [(pIndepFun_iff_fiberCond_eq P _ _ _).mp (hind_y h.2.1) a b' hib'P hb'P q_plus,
          (pIndepFun_iff_fiberCond_eq Q _ _ _).mp (hind_y h.2.2.1) a b' hib'Q hb'Q q_plus]
        have h_tail_eq := equalTransitions_tail_map_eq h (n - (i.val + 1)) i rfl b' hb'P hb'Q
        have h_fac : ∀ ω₁ ω₂,
            (fun (k : {m : Fin n // i.val < m.val}) ↦ (x k.1).proj ω₁) =
              (fun (k : {m : Fin n // i.val < m.val}) ↦ (x k.1).proj ω₂) →
            y_plus.proj ω₁ = y_plus.proj ω₂ := by
          intro ω₁ ω₂ hω
          have h_all : ∀ (S : Finset (Fin n)), (∀ k ∈ S, (x k).rel ω₁ ω₂) →
              (finsetProd x S).rel ω₁ ω₂ := fun S ↦ by
            rw [finsetProd_def]
            induction S using Finset.induction_on with
            | empty => intro _; rw [Finset.prod_empty, rvClass_rel_one]; trivial
            | @insert k s hk ihs =>
              intro hs
              rw [Finset.prod_insert hk, rvClass_rel_mul]
              exact ⟨hs k (Finset.mem_insert_self k s),
                ihs fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)⟩
          exact Quotient.sound (h_all I_plus fun k hk ↦
            Quotient.exact (congrFun hω ⟨k, (Finset.mem_filter.mp hk).2⟩))
        exact congrArg (fun p : PMF _ ↦ p q_plus) (map_eq_of_factors h_tail_eq h_fac)
    let _ := (x i).fintypeQuot
    have h_denom : P_a.map y_plus.proj q_plus = Q_a.map y_plus.proj q_plus := by
      rw [← sum_map_pair_fst P_a (x i).proj y_plus.proj q_plus,
        ← sum_map_pair_fst Q_a (x i).proj y_plus.proj q_plus]
      exact Finset.sum_congr rfl fun b' _ ↦ h_joint_eq b'
    ext b
    rw [fiberCond_map_apply P_a y_plus.proj (x i).proj q_plus hqp_Pa b,
      fiberCond_map_apply Q_a y_plus.proj (x i).proj q_plus hqp_Qa b,
      map_eq_of_preimage_eq P_a (g := fun ω ↦ ((x i).proj ω, y_plus.proj ω))
        (a := (q_plus, b)) (b := (b, q_plus)) (fun ω ↦ by simp [Prod.ext_iff, and_comm]),
      map_eq_of_preimage_eq Q_a (g := fun ω ↦ ((x i).proj ω, y_plus.proj ω))
        (a := (q_plus, b)) (b := (b, q_plus)) (fun ω ↦ by simp [Prod.ext_iff, and_comm]),
      h_joint_eq b, h_denom]

end StabilityUnderConditioning

end Papers.arxiv_2407_02134
