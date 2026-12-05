module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Gretchen L. Matthews,
   Welington Santos, "Fractional decoding of algebraic geometry codes over extension fields",
   arXiv:2404.07201 (v1), https://arxiv.org/abs/2404.07201. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07201.InterleavedErrorProjection

import Mathlib.FieldTheory.Finiteness

/-!
# Global Hamming-Weight `F`-Error BMS Failure Bounds and Recovery

This module lifts the support-conditioned `spuriousErrorsOn` bounds to the full Hamming sphere
(`hammingNorm err = e`) and Hamming ball (`hammingNorm err ≤ e`) over `ι → F`, proving the
closed-form failure probability threshold `q / (q^c * (q - 1))` and deterministic BMS decoding
recovery whenever `directDownloadArray hm ζ pVal (ev(f) + err)` exhibits no spurious BMS
solution — including errors whose projection vanishes at one or more coordinates — under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2404.07201».errorsWeightEq`, `Papers.«arxiv-2404.07201».errorsWeightLe`,
  `Papers.«arxiv-2404.07201».spuriousErrorsWeightEq`,
  `Papers.«arxiv-2404.07201».spuriousErrorsWeightLe`,
  `Papers.«arxiv-2404.07201».card_errorsWeightEq`: Hamming spheres/balls and spurious error sets
  over `ι → F`.
- `Papers.«arxiv-2404.07201».prob_spuriousErrorsWeightEq_le_threshold`,
  `Papers.«arxiv-2404.07201».prob_spuriousErrorsWeightLe_le_threshold`: global failure
  probability bounds over all `ι → F` error vectors of weight `= e` and `≤ e`.
- `Papers.«arxiv-2404.07201».bms_recovers_of_not_spurious_error`,
  `Papers.«arxiv-2404.07201».bms_recovers_of_notMem_spuriousErrorsOn`: deterministic BMS
  recovery for arbitrary `F`-error vectors avoiding spurious BMS solutions.

## Source correspondence

- `FDONTC.tex` (`arXiv:2404.07201v1`), Section 3.3
  (`\label{s:decoding_interleaved}`, Proposition `\label{P:interleaved}`, lines 600–606).
-/

public section

namespace Papers.arxiv_2404_07201

open TauCeti TauCeti.AlgebraicGeometry

section GlobalWeightBoundsAndRecovery

private theorem card_ne_zero_eq'' (γ : Type*) [Fintype γ] [DecidableEq γ] [Zero γ] :
    Fintype.card {x : γ // x ≠ (0 : γ)} = Fintype.card γ - 1 := by
  have h1 : Fintype.card {x : γ // x = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun x ↦ Subtype.ext x.2⟩
  rw [Fintype.card_subtype_compl (fun x : γ ↦ x = 0), h1]

private def errSupport {ι' F' : Type*} [Fintype ι'] [DecidableEq F'] [Zero F']
    (err : ι' → F') : Finset ι' :=
  Finset.univ.filter fun j ↦ err j ≠ 0

private theorem hammingNorm_eq_card_errSupport {ι' F' : Type*} [Fintype ι'] [DecidableEq F']
    [Zero F'] (err : ι' → F') : hammingNorm err = (errSupport err).card :=
  rfl

private noncomputable def extendToFull {ι' F' : Type*} [Zero F'] (E : Finset ι')
    (err : ↥E → {x : F' // x ≠ 0}) (j : ι') : F' :=
  @dite _ (j ∈ E) (Classical.propDecidable _) (fun hj ↦ (err ⟨j, hj⟩).1) (fun _ ↦ 0)

private theorem errSupport_extendToFull {ι' F' : Type*} [Fintype ι'] [DecidableEq F'] [Zero F']
    (E : Finset ι') (err : ↥E → {x : F' // x ≠ 0}) :
    errSupport (extendToFull E err) = E := by
  ext j
  rw [errSupport, Finset.mem_filter, and_iff_right (Finset.mem_univ j)]
  dsimp only [extendToFull]
  by_cases hj : j ∈ E
  · rw [dite_eq_left hj]; exact iff_of_true (err ⟨j, hj⟩).2 hj
  · rw [dite_eq_right hj]; simp [hj]

private theorem extendToFull_injective {ι' F' : Type*} [Zero F'] (E : Finset ι') :
    Function.Injective (extendToFull (F' := F') E) := by
  intro e1 e2 heq; ext j
  have hj := congrFun heq j.1
  dsimp only [extendToFull] at hj
  rwa [dite_eq_left j.2, dite_eq_left j.2] at hj

private theorem card_errSupport_eq {F ι : Type*} [Zero F] [Fintype F] [Fintype ι] [DecidableEq F]
    [DecidableEq ι] (E : Finset ι) :
    (Finset.univ.filter fun err : ι → F ↦ errSupport err = E).card =
      (Fintype.card F - 1) ^ E.card := by
  have heq := Finset.card_bij (s := (Finset.univ : Finset (↥E → {x : F // x ≠ 0})))
    (t := Finset.univ.filter fun err : ι → F ↦ errSupport err = E)
    (fun err _ ↦ extendToFull E err)
    (fun err _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, errSupport_extendToFull E err⟩)
    (fun _ _ _ _ h ↦ extendToFull_injective E h)
    (fun err herr ↦ ?_)
  · rw [← heq, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, card_ne_zero_eq'']
  · have hE : errSupport err = E := (Finset.mem_filter.mp herr).2
    refine ⟨fun j ↦ ⟨err j.1, by
      have hj : j.1 ∈ errSupport err := by rw [hE]; exact j.2
      exact (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, funext fun j ↦ ?_⟩
    dsimp only [extendToFull]
    by_cases hj : j ∈ E
    · rw [dite_eq_left hj]
    · rw [dite_eq_right hj]; by_contra hne
      exact hj (hE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne⟩)

variable {B K F K_l ι : Type*} [Field B] [Field K] [Field F] [Field K_l]
  [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
  [Algebra.IsIntegral K K_l]
  [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]

omit [Algebra.IsSeparable B F] in
private theorem proj_extendToFull_eq {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (P : ι → Place B K)
    (hP : ∀ j, (P j).degree = 1) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers) (E : Finset ι)
    (err : ↥E → {x : F // x ≠ 0}) :
    (fun j ↦ directErrorProjection hm ζ
        (fun t ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩) (extendToFull E err j)) =
      extendArrayByZero E (fun j ↦ directErrorProjection hm ζ
        (fun t ↦ (P j.1).evalAtRational (hP j.1) ⟨p t, hpP t j.1⟩) (err j).1) := by
  ext j t
  dsimp only [extendToFull]
  by_cases hj : j ∈ E
  · rw [dite_eq_left hj, extendArrayByZero_of_mem _ hj]
  · rw [dite_eq_right hj, map_zero, extendArrayByZero_of_notMem _ hj]

/-- Finset of all error vectors `err : ι → F` of exact Hamming weight `e`. -/
def errorsWeightEq [Fintype F] [Fintype ι] [DecidableEq F] [DecidableEq ι] (e : ℕ) :
    Finset (ι → F) :=
  Finset.univ.filter fun err : ι → F ↦ hammingNorm err = e

theorem mem_errorsWeightEq_iff [Fintype F] [Fintype ι] [DecidableEq F] [DecidableEq ι]
    (e : ℕ) (err : ι → F) :
    err ∈ errorsWeightEq e ↔ hammingNorm err = e := by
  simp only [errorsWeightEq, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Finset of all error vectors `err : ι → F` of Hamming weight at most `e`. -/
def errorsWeightLe [Fintype F] [Fintype ι] [DecidableEq F] [DecidableEq ι] (e : ℕ) :
    Finset (ι → F) :=
  Finset.univ.filter fun err : ι → F ↦ hammingNorm err ≤ e

theorem mem_errorsWeightLe_iff [Fintype F] [Fintype ι] [DecidableEq F] [DecidableEq ι]
    (e : ℕ) (err : ι → F) :
    err ∈ errorsWeightLe e ↔ hammingNorm err ≤ e := by
  simp only [errorsWeightLe, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Finset of all error vectors `err : ι → F` of exact Hamming weight `e` causing a spurious BMS
solution after downloading `m` virtual projections. -/
noncomputable def spuriousErrorsWeightEq [Fintype F] [Fintype ι] [DecidableEq F]
    [DecidableEq ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (e α : ℕ) : Finset (ι → F) := by
  classical
  exact Finset.univ.filter fun err ↦
    hammingNorm err = e ∧
    HasSpuriousBMSSolution hexK hcc hK hP hPne hm ζ p hpP f e α
      (fun j ↦ directErrorProjection hm ζ
        (fun t ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩) (err j))

theorem mem_spuriousErrorsWeightEq_iff [Fintype F] [Fintype ι] [DecidableEq F]
    [DecidableEq ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (e α : ℕ) (err : ι → F) :
    err ∈ spuriousErrorsWeightEq hexK hcc hK hP hPne hm ζ p hpP f e α ↔
      hammingNorm err = e ∧
      HasSpuriousBMSSolution hexK hcc hK hP hPne hm ζ p hpP f e α
        (fun j ↦ directErrorProjection hm ζ
          (fun t ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩) (err j)) := by
  classical
  simp only [spuriousErrorsWeightEq, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Finset of all error vectors `err : ι → F` of Hamming weight at most `e` causing a spurious BMS
solution after downloading `m` virtual projections. -/
noncomputable def spuriousErrorsWeightLe [Fintype F] [Fintype ι] [DecidableEq F]
    [DecidableEq ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (e α : ℕ) : Finset (ι → F) := by
  classical
  exact Finset.univ.filter fun err ↦
    hammingNorm err ≤ e ∧
    HasSpuriousBMSSolution hexK hcc hK hP hPne hm ζ p hpP f e α
      (fun j ↦ directErrorProjection hm ζ
        (fun t ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩) (err j))

theorem mem_spuriousErrorsWeightLe_iff [Fintype F] [Fintype ι] [DecidableEq F]
    [DecidableEq ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (e α : ℕ) (err : ι → F) :
    err ∈ spuriousErrorsWeightLe hexK hcc hK hP hPne hm ζ p hpP f e α ↔
      hammingNorm err ≤ e ∧
      HasSpuriousBMSSolution hexK hcc hK hP hPne hm ζ p hpP f e α
        (fun j ↦ directErrorProjection hm ζ
          (fun t ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩) (err j)) := by
  classical
  simp only [spuriousErrorsWeightLe, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem card_filter_errSupport_spurious_eq [Fintype F] [Fintype ι]
    [DecidableEq F] [DecidableEq ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (e α : ℕ) (S_wt : Finset (ι → F)) (E : Finset ι)
    (hS_wt : ∀ err : ι → F, errSupport err = E →
      (err ∈ S_wt ↔
        HasSpuriousBMSSolution hexK hcc hK hP hPne hm ζ p hpP f e α
          (fun j ↦ directErrorProjection hm ζ
            (fun t ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩) (err j)))) :
    (S_wt.filter fun err ↦ errSupport err = E).card =
      (spuriousErrorsOn hexK hcc hK hP hPne hm ζ p hpP f e α E).card := by
  symm
  refine Finset.card_bij (fun err _ ↦ extendToFull E err) ?_
    (fun _ _ _ _ h ↦ extendToFull_injective E h) ?_
  · intro err herr
    have hsp := (mem_spuriousErrorsOn_iff hexK hcc hK hP hPne hm ζ p hpP f e α E err).mp herr
    rw [← proj_extendToFull_eq hm ζ P hP p hpP E err] at hsp
    have hsupp := errSupport_extendToFull E err
    exact Finset.mem_filter.mpr ⟨(hS_wt _ hsupp).mpr hsp, hsupp⟩
  · intro err herr
    obtain ⟨hmem, hE⟩ := Finset.mem_filter.mp herr
    have hsp := (hS_wt err hE).mp hmem
    let err0 : ↥E → {x : F // x ≠ 0} := fun j ↦
      ⟨err j.1, by have hj : j.1 ∈ errSupport err := by rw [hE]; exact j.2
                   exact (Finset.mem_filter.mp hj).2⟩
    have herr_eq : extendToFull E err0 = err := funext fun j ↦ by
      dsimp only [extendToFull, err0]
      by_cases hj : j ∈ E
      · rw [dite_eq_left hj]
      · rw [dite_eq_right hj]; by_contra hne
        exact hj (hE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne⟩)
    refine ⟨err0, ?_, herr_eq⟩
    rw [mem_spuriousErrorsOn_iff, ← proj_extendToFull_eq hm ζ P hP p hpP E err0, herr_eq]
    exact hsp

/-- Exact cardinality of the Hamming sphere `{err : ι → F | hammingNorm err = e}`. -/
theorem card_errorsWeightEq [Fintype F] [Fintype ι] [DecidableEq F] [DecidableEq ι] (e : ℕ) :
    (errorsWeightEq (F := F) (ι := ι) e).card =
      (Fintype.card ι).choose e * (Fintype.card F - 1) ^ e := by
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := errorsWeightEq (F := F) (ι := ι) e)
    (t := (Finset.univ : Finset ι).powersetCard e) (f := errSupport)
    fun err herr ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,
        (hammingNorm_eq_card_errSupport err).symm.trans ((mem_errorsWeightEq_iff e err).mp herr)⟩
  rw [hsum]
  have hfib : ∀ E ∈ (Finset.univ : Finset ι).powersetCard e,
      ((errorsWeightEq (F := F) (ι := ι) e).filter fun err ↦ errSupport err = E).card =
        (Fintype.card F - 1) ^ e := by
    intro E hE
    have hEc := (Finset.mem_powersetCard.mp hE).2
    have hfilt : ((errorsWeightEq (F := F) (ι := ι) e).filter fun err ↦ errSupport err = E) =
        Finset.univ.filter fun err : ι → F ↦ errSupport err = E := by
      ext err; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_errorsWeightEq_iff,
        hammingNorm_eq_card_errSupport]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hEc, h⟩⟩
    rw [hfilt, card_errSupport_eq E, hEc]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    smul_eq_mul]

/-- Global failure-probability bound over all `ι → F` error vectors of exact Hamming weight `e`:
at most `q / (q^c * (q - 1))`. -/
theorem prob_spuriousErrorsWeightEq_le_threshold [Fintype B] [Fintype F] [Fintype ι]
    [DecidableEq F] [DecidableEq ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m e α : ℕ} (hm0 : 0 < m) (hml : m < l)
    {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (hp0 : ∀ j : ι, ∀ t₁ t₂ : Fin m,
      (P j).evalAtRational (hP j) ⟨p t₁, hpP t₁ j⟩ = 0 →
      (P j).evalAtRational (hP j) ⟨p t₂, hpP t₂ j⟩ = 0 → t₁ = t₂)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hml.le ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    (hdeg : (genus B K + e + α : ℤ) < Fintype.card ι) (c : ℝ)
    (hc : (e : ℝ) ≤
      ((Fintype.card ι : ℤ) - genus B K - α - 1 : ℤ) * vpBmsSlope (Fintype.card B) m -
        (c - 1) / ((m : ℝ) + vpBmsRatioLog (Fintype.card B) m)) :
    ((spuriousErrorsWeightEq hexK hcc hK hP hPne hml.le ζ p hpP f e α).card : ℝ) /
        ((errorsWeightEq (F := F) (ι := ι) e).card : ℝ) ≤
      (Fintype.card B : ℝ) / ((Fintype.card B : ℝ) ^ c * ((Fintype.card B : ℝ) - 1)) := by
  let q := Fintype.card B
  let θ : ℝ := (q : ℝ) / ((q : ℝ) ^ c * ((q : ℝ) - 1))
  have hFcard : Fintype.card F = q ^ l := by
    have _ : Module.Finite B F := Module.Finite.of_basis hDual.basisLeft
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := B) (V := F),
      Nat.card_eq_fintype_card, hDual.finrank_eq]
  have hql_gt1 : (1 : ℝ) < (q : ℝ) ^ l :=
    one_lt_pow₀ (by exact_mod_cast (by have := Fintype.one_lt_card (α := B); omega : 1 < q))
      (by omega)
  have hqlm1_pos : (0 : ℝ) < (q : ℝ) ^ l - 1 := by linarith
  have hAll_pos : 0 < (errorsWeightEq (F := F) (ι := ι) e).card := by
    rw [card_errorsWeightEq, hFcard]
    exact mul_pos (Nat.choose_pos (by omega))
      (pow_pos (Nat.sub_pos_of_lt (one_lt_pow₀ (Fintype.one_lt_card (α := B)) (by omega))) e)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := spuriousErrorsWeightEq hexK hcc hK hP hPne hml.le ζ p hpP f e α)
    (t := (Finset.univ : Finset ι).powersetCard e) (f := errSupport)
    fun err herr ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (hammingNorm_eq_card_errSupport err).symm.trans
        ((mem_spuriousErrorsWeightEq_iff hexK hcc hK hP hPne hml.le ζ p hpP f e α err).mp
          herr).1⟩
  have hterm : ∀ E ∈ (Finset.univ : Finset ι).powersetCard e,
      (((spuriousErrorsWeightEq hexK hcc hK hP hPne hml.le ζ p hpP f e α).filter
          fun err ↦ errSupport err = E).card : ℝ) ≤
        θ * ((q : ℝ) ^ l - 1) ^ e := by
    intro E hE
    have hEc := (Finset.mem_powersetCard.mp hE).2
    rw [card_filter_errSupport_spurious_eq hexK hcc hK hP hPne hml.le ζ p hpP f e α _ E
      fun err hsupp ↦ by
        rw [mem_spuriousErrorsWeightEq_iff, hammingNorm_eq_card_errSupport, hsupp, hEc]
        exact and_iff_right rfl]
    have hprob := prob_spuriousErrorsOn_le_threshold hexK hcc hK hPinf hPinj hP hPne hm0 hml hDual
      p hpP E hEc (fun j _ ↦ hp0 j) f hTt hdeg c hc
    exact (div_le_iff₀ (pow_pos hqlm1_pos e)).mp hprob
  have hBad_le : ((spuriousErrorsWeightEq hexK hcc hK hP hPne hml.le ζ p hpP f e α).card : ℝ) ≤
      ((errorsWeightEq (F := F) (ι := ι) e).card : ℝ) * θ := by
    rw [hsum, Nat.cast_sum]
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul,
      card_errorsWeightEq, hFcard]
    have hq1_nat : 1 ≤ q ^ l := Nat.one_le_pow l q Fintype.card_pos
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq1_nat, Nat.cast_pow, Nat.cast_one]
    ring
  exact (div_le_iff₀ (Nat.cast_pos.mpr hAll_pos)).mpr (hBad_le.trans_eq (mul_comm _ _))

/-- Global failure-probability bound over all `ι → F` error vectors of Hamming weight at most `e`
(`wt(e) ≤ ...` in Proposition `\label{P:interleaved}`): at most `q / (q^c * (q - 1))`. -/
theorem prob_spuriousErrorsWeightLe_le_threshold [Fintype B] [Fintype F] [Fintype ι]
    [DecidableEq F] [DecidableEq ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m e α : ℕ} (hm0 : 0 < m) (hml : m < l)
    {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (hp0 : ∀ j : ι, ∀ t₁ t₂ : Fin m,
      (P j).evalAtRational (hP j) ⟨p t₁, hpP t₁ j⟩ = 0 →
      (P j).evalAtRational (hP j) ⟨p t₂, hpP t₂ j⟩ = 0 → t₁ = t₂)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hml.le ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    (hdeg : (genus B K + e + α : ℤ) < Fintype.card ι) (c : ℝ)
    (hc : (e : ℝ) ≤
      ((Fintype.card ι : ℤ) - genus B K - α - 1 : ℤ) * vpBmsSlope (Fintype.card B) m -
        (c - 1) / ((m : ℝ) + vpBmsRatioLog (Fintype.card B) m)) :
    ((spuriousErrorsWeightLe hexK hcc hK hP hPne hml.le ζ p hpP f e α).card : ℝ) /
        ((errorsWeightLe (F := F) (ι := ι) e).card : ℝ) ≤
      (Fintype.card B : ℝ) / ((Fintype.card B : ℝ) ^ c * ((Fintype.card B : ℝ) - 1)) := by
  let q := Fintype.card B
  let θ : ℝ := (q : ℝ) / ((q : ℝ) ^ c * ((q : ℝ) - 1))
  let Supps : Finset (Finset ι) := Finset.univ.powerset.filter fun E : Finset ι ↦ E.card ≤ e
  have hFcard : Fintype.card F = q ^ l := by
    have _ : Module.Finite B F := Module.Finite.of_basis hDual.basisLeft
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := B) (V := F),
      Nat.card_eq_fintype_card, hDual.finrank_eq]
  have hql_gt1 : (1 : ℝ) < (q : ℝ) ^ l :=
    one_lt_pow₀ (by exact_mod_cast (by have := Fintype.one_lt_card (α := B); omega : 1 < q))
      (by omega)
  have hqlm1_pos : (0 : ℝ) < (q : ℝ) ^ l - 1 := by linarith
  have hAll_pos : 0 < (errorsWeightLe (F := F) (ι := ι) e).card :=
    Finset.card_pos.mpr ⟨0, (mem_errorsWeightLe_iff e 0).mpr (by simp)⟩
  have hBad_sum := Finset.card_eq_sum_card_fiberwise
    (s := spuriousErrorsWeightLe hexK hcc hK hP hPne hml.le ζ p hpP f e α)
    (t := Supps) (f := errSupport)
    fun err herr ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by
        rw [← hammingNorm_eq_card_errSupport err]
        exact ((mem_spuriousErrorsWeightLe_iff hexK hcc hK hP hPne hml.le ζ p hpP f e α err).mp
          herr).1⟩
  have hAll_sum := Finset.card_eq_sum_card_fiberwise
    (s := errorsWeightLe (F := F) (ι := ι) e) (t := Supps) (f := errSupport)
    fun err herr ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by
        rw [← hammingNorm_eq_card_errSupport err]
        exact (mem_errorsWeightLe_iff e err).mp herr⟩
  have hAll_fib : ∀ E ∈ Supps,
      ((errorsWeightLe (F := F) (ι := ι) e).filter fun err ↦ errSupport err = E).card =
        (q ^ l - 1) ^ E.card := by
    intro E hE
    have hEc : E.card ≤ e := (Finset.mem_filter.mp hE).2
    have hfilt : ((errorsWeightLe (F := F) (ι := ι) e).filter fun err ↦ errSupport err = E) =
        Finset.univ.filter fun err : ι → F ↦ errSupport err = E := by
      ext err; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_errorsWeightLe_iff,
        hammingNorm_eq_card_errSupport]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hEc, h⟩⟩
    rw [hfilt, card_errSupport_eq E, hFcard]
  have hBad_fib : ∀ E ∈ Supps,
      (((spuriousErrorsWeightLe hexK hcc hK hP hPne hml.le ζ p hpP f e α).filter
          fun err ↦ errSupport err = E).card : ℝ) ≤
        θ * ((q : ℝ) ^ l - 1) ^ E.card := by
    intro E hE
    have hEc : E.card ≤ e := (Finset.mem_filter.mp hE).2
    rw [card_filter_errSupport_spurious_eq hexK hcc hK hP hPne hml.le ζ p hpP f e α _ E
      fun err hsupp ↦ by
        rw [mem_spuriousErrorsWeightLe_iff, hammingNorm_eq_card_errSupport, hsupp]
        exact and_iff_right hEc]
    have hprob := prob_spuriousErrorsOn_le_threshold_of_le hexK hcc hK hPinf hPinj hP hPne hm0 hml
      hDual p hpP E hEc (fun j _ ↦ hp0 j) f hTt hdeg c hc
    exact (div_le_iff₀ (pow_pos hqlm1_pos E.card)).mp hprob
  have hBad_le : ((spuriousErrorsWeightLe hexK hcc hK hP hPne hml.le ζ p hpP f e α).card : ℝ) ≤
      ((errorsWeightLe (F := F) (ι := ι) e).card : ℝ) * θ := by
    rw [hBad_sum, Nat.cast_sum]
    refine (Finset.sum_le_sum hBad_fib).trans ?_
    rw [← Finset.mul_sum, mul_comm θ]
    refine le_of_eq (congrArg (· * θ) ?_)
    rw [hAll_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    rw [hAll_fib E hE]
    have hq1_nat : 1 ≤ q ^ l := Nat.one_le_pow l q Fintype.card_pos
    rw [Nat.cast_pow, Nat.cast_sub hq1_nat, Nat.cast_pow, Nat.cast_one]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hAll_pos)).mpr (hBad_le.trans_eq (mul_comm _ _))

/-- Deterministic BMS recovery theorem for any `F`-error vector `err : ι → F` of weight at most
`e` (including vectors whose projection `directErrorProjection ... (err j)` vanishes at one or
more coordinates `j`): if the projected error array produces no spurious BMS solution, then the
BMS linear system formed from `directDownloadArray hm ζ pVal (ev(f) + err)` has a nonzero kernel
vector and every nonzero kernel vector uniquely recovers `f` and `ev(f)`. -/
theorem bms_recovers_of_not_spurious_error [Fintype ι] [DecidableEq F]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m e α s s' : ℕ} (hβ : β < Fintype.card ι) (hm0 : 0 < m) (hm : m ≤ l)
    (hdeg : genus B K + e + α < Fintype.card ι)
    {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (pVal : Fin m → ι → B)
    (hpVal : ∀ t j, pVal t j = (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP
      (G := (β : ℤ) • WeilDivisor.ofPoint P_inf)
      (fun j ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
        mul_zero])) I)
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + e : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    {err w : ι → F}
    (hw : w = Divisor.goppaEvalLinearMap
      (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
      (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j)
        (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])) f +
      err)
    (herrWt : hammingNorm err ≤ e)
    (herrNoSpur : ¬ HasSpuriousBMSSolution hexK hcc hK hP hPne hm ζ p hpP f e α
      (fun j ↦ directErrorProjection hm ζ
        (fun t ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩) (err j))) :
    let wArr : Fin m → ι → B := directDownloadArray hm ζ pVal w
    (∃ v ∈ LinearMap.ker (bmsFullMatrix (l := l) hP hPne bN bD wArr).mulVecLin, v ≠ 0) ∧
    (∀ v ∈ LinearMap.ker (bmsFullMatrix (l := l) hP hPne bN bD wArr).mulVecLin, v ≠ 0 →
      bmsRecoverSection hexK hcc hK ((β : ℤ) • WeilDivisor.ofPoint P_inf) hm ζ p bN bD v = f ∧
      bmsRecoverEval hexK hcc hK hP (G := (β : ℤ) • WeilDivisor.ofPoint P_inf)
        (fun j ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
          mul_zero]) hm ζ p bN bD v =
        Divisor.goppaEvalLinearMap
          (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
          (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j)
            (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
              mul_zero])) f) := by
  classical
  let y : ι → Fin m → B := fun j ↦ directErrorProjection hm ζ
    (fun t ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩) (err j)
  have hySupp : (Finset.univ.filter (fun j : ι ↦ ∃ t : Fin m, y j t ≠ 0)).card ≤ e := by
    refine le_trans (Finset.card_le_card fun j hj ↦ ?_) herrWt
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hj0 ↦ ht ?_⟩
    simp [y, hj0]
  have hw_eq : directDownloadArray hm ζ pVal w =
      fun t j ↦ (P j).evalAtRational (hP j)
        ⟨virtualProjFun hexK hcc hK hm ζ p t f,
          virtualProjFun_mem_integers hexK hcc hK hm ζ p t f
            (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
              mul_zero])
            (hpP t j)⟩ +
        y j t := by
    ext t j
    rw [hw, directDownloadArray_add, Pi.add_apply, Pi.add_apply,
      directDownloadArray_goppaEvalLinearMap hexK hcc hK hP
        (fun j ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
          mul_zero])
        hm hDual p hpP pVal hpVal f t j,
      directDownloadArray_apply, ← directErrorProjection_apply]
    congr 1
    exact congrFun (congrArg (directErrorProjection hm ζ · (err j))
      (funext fun s ↦ hpVal s j)) t
  intro wArr
  dsimp only [wArr]
  rw [hw_eq]
  exact bms_recovers_of_not_hasSpuriousBMSSolution hexK hcc hK hPinf hPinj hP hPne hβ hm0 hm hdeg
    hDual p hpt0 hpP A hAnn hIsub hI bN bD f hTt hySupp herrNoSpur

/-- Complement-of-`spuriousErrorsOn` specialization: for any `err : ↥E → {x : F // x ≠ 0}` with
`E.card ≤ e` and `err ∉ spuriousErrorsOn ... E` (even if `directErrorProjection` vanishes at one
or more `j ∈ E`), extending `err` by zero recovers `f` and `ev(f)` via BMS decoding. -/
theorem bms_recovers_of_notMem_spuriousErrorsOn [Fintype F] [Fintype ι] [DecidableEq ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m e α s s' : ℕ} (hβ : β < Fintype.card ι) (hm0 : 0 < m) (hm : m ≤ l)
    (hdeg : genus B K + e + α < Fintype.card ι)
    {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (pVal : Fin m → ι → B)
    (hpVal : ∀ t j, pVal t j = (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP
      (G := (β : ℤ) • WeilDivisor.ofPoint P_inf)
      (fun j ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
        mul_zero])) I)
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + e : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    (E : Finset ι) (hEcard : E.card ≤ e)
    {err : ↥E → {x : F // x ≠ 0}}
    (herr : err ∉ spuriousErrorsOn hexK hcc hK hP hPne hm ζ p hpP f e α E)
    {w : ι → F}
    (hw : w = Divisor.goppaEvalLinearMap
      (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
      (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j)
        (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])) f +
      (fun j ↦ if hj : j ∈ E then (err ⟨j, hj⟩).1 else 0)) :
    let wArr : Fin m → ι → B := directDownloadArray hm ζ pVal w
    (∃ v ∈ LinearMap.ker (bmsFullMatrix (l := l) hP hPne bN bD wArr).mulVecLin, v ≠ 0) ∧
    (∀ v ∈ LinearMap.ker (bmsFullMatrix (l := l) hP hPne bN bD wArr).mulVecLin, v ≠ 0 →
      bmsRecoverSection hexK hcc hK ((β : ℤ) • WeilDivisor.ofPoint P_inf) hm ζ p bN bD v = f ∧
      bmsRecoverEval hexK hcc hK hP (G := (β : ℤ) • WeilDivisor.ofPoint P_inf)
        (fun j ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
          mul_zero]) hm ζ p bN bD v =
        Divisor.goppaEvalLinearMap
          (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
          (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j)
            (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
              mul_zero])) f) := by
  classical
  let errFull : ι → F := fun j ↦ if hj : j ∈ E then (err ⟨j, hj⟩).1 else 0
  have herrWt : hammingNorm errFull ≤ e := by
    refine le_trans (Finset.card_le_card fun j hj ↦ ?_) hEcard
    have hne := (Finset.mem_filter.mp hj).2
    by_contra hjE
    exact hne (by simp [errFull, hjE])
  have herrNoSpur : ¬ HasSpuriousBMSSolution hexK hcc hK hP hPne hm ζ p hpP f e α
      (fun j ↦ directErrorProjection hm ζ
        (fun t ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩) (errFull j)) := by
    have hproj : (fun j ↦ directErrorProjection hm ζ
          (fun t ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩) (errFull j)) =
        extendArrayByZero E (fun j ↦ directErrorProjection hm ζ
          (fun t ↦ (P j.1).evalAtRational (hP j.1) ⟨p t, hpP t j.1⟩) (err j).1) := by
      ext j t; dsimp only [errFull]
      by_cases hj : j ∈ E
      · rw [dite_eq_left hj, extendArrayByZero_of_mem _ hj]
      · rw [dite_eq_right hj, map_zero, extendArrayByZero_of_notMem _ hj]
    rw [hproj]
    exact (mem_spuriousErrorsOn_iff hexK hcc hK hP hPne hm ζ p hpP f e α E err).not.mp herr
  exact bms_recovers_of_not_spurious_error hexK hcc hK hPinf hPinj hP hPne hβ hm0 hm hdeg hDual
    p hpt0 hpP pVal hpVal A hAnn hIsub hI bN bD f hTt hw herrWt herrNoSpur

end GlobalWeightBoundsAndRecovery

end Papers.arxiv_2404_07201
