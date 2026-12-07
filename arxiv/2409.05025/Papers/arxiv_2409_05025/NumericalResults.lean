module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khai Doan, Marios Avgeris, Aris Leivadeas,
   Ioannis Lambadaris, Wonjae Shin, "Cooperative Learning-Based Framework for VNF Caching and
   Placement Optimization over Low Earth Orbit Satellite Networks", arXiv:2409.05025 (v1),
   https://arxiv.org/abs/2409.05025v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05025.BayesianCaching
public import TauCeti.Probability.Distributions.Zipf.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.CardEmbedding

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section VI: Numerical Setup Combinatorics, Algorithm 3 Sample Space, and Zipf Popularity

This module formalizes the exact combinatorial and distributional results of Section VI of Khai
Doan, Marios Avgeris, Aris Leivadeas, Ioannis Lambadaris, and Wonjae Shin, *Cooperative
Learning-Based Framework for VNF Caching and Placement Optimization over Low Earth Orbit Satellite
Networks* (`arXiv:2409.05025v1`), under standard Lean axioms.

## Main declarations

- `sec6B1Chains`, `sec6B1Spec`, `card_setCachingStrategy_sec6B1`,
  `card_validSetCachingStrategy_sec6B1`: Section VI-B-1 3-satellite configuration ($V = 3$,
  $|\mathbb{F}_v| = 2$, $\mathbb{S}_1 = \{2, 3\}$, $\mathbb{S}_2 = \{1, 2, 3\}$), proving that
  Condition (ii) alone gives $3^3 = 27$ strategies whereas imposing Condition (i) leaves $25$.
- `OrderedVnfSequence`, `orderedVnfSequenceEquiv`, `card_orderedVnfSequence`,
  `card_orderedVnfSequence_ten`: Algorithm 3 (`Random SFC Request Generation`, lines 1000–1019)
  sample space of nonempty duplicate-free VNF sequences, bijection with ordered $\nu$-tuples,
  exact cardinality $\sum_{\nu=1}^F \nu!\binom{F}{\nu}$, and evaluation at $F = 10$ to `9864100`.
- `zipfVnfProb`, `zipfVnfProb_eq_finiteZipfMeasure_real`, `isProbDist_zipfVnfProb`,
  `zipfVnfProb_strictAnti`, `zipfVnfProb_top_lt_of_lt`, `zipfVnfProb_ten_top_one_half_lt_four`:
  Zipf VNF popularity distribution $\mathcal{D}_F$ (Section VI-B-4, line 1159), strict
  anti-monotonicity for $\chi > 0$, and top-1 popularity concentration growth from $\chi = 1.5$ to
  $\chi = 4$.

## Source correspondence

- Section VI-B-1, Table III (SFCs 1–2): `sec6B1Chains`, `sec6B1Spec`,
  `card_setCachingStrategy_sec6B1`, `card_validSetCachingStrategy_sec6B1`.
- Section VI-A-3, Algorithm 3 (Random SFC Request Generation):
  `OrderedVnfSequence`, `orderedVnfSequenceEquiv`, `card_orderedVnfSequence`,
  `card_orderedVnfSequence_ten`.
- Section VI-B-4 (Zipf VNF popularity $\mathcal{D}_F$ with $\chi = 1.5$ and $\chi = 4$):
  `zipfVnfProb`, `zipfVnfProb_eq_finiteZipfMeasure_real`, `isProbDist_zipfVnfProb`,
  `zipfVnfProb_pos`, `zipfVnfProb_strictAnti`, `zipfVnfProb_top_lt_of_lt`,
  `zipfVnfProb_ten_top_one_half_lt_four`.

## Formalization Notes

- Section V-B-1 / Section VI-B-1 (`arXiv:2409.05025v1`, line 1063 vs line 689): line 1063 states
  that with $V = 3$, $|\mathbb{F}_v| = 2$, and $\mathbb{S}_1 \cup \mathbb{S}_2 = \{1, 2, 3\}$
  ($\mathbb{S}_1 = \{2, 3\}$, $\mathbb{S}_2 = \{1, 2, 3\}$), the search space has
  $|\boldsymbol{\Theta}| = 3^3 = 27$ strategies; $27$ counts Condition-(ii) triples
  (`card_setCachingStrategy_sec6B1`), whereas Condition (i) on line 689 excludes
  $(\{1,2\},\{1,2\},\{1,2\})$ and $(\{1,3\},\{1,3\},\{1,3\})$, leaving $25$ strategies
  (`card_validSetCachingStrategy_sec6B1`).
-/

public section

namespace Papers.arxiv_2409_05025

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set TauCeti.Probability

section Section6B1SearchSpace

/-- Supported SFCs for the $3$-satellite setup ($\mathbb{H} = \{0, 1\}$ with VNF sets
$\{1, 2\}$ and $\{0, 1, 2\}$ in $0$-based indexing, corresponding to $\{2, 3\}$ and $\{1, 2, 3\}$
in $1$-based indexing). -/
def sec6B1Chains : Fin 2 → ServiceChain 3 3
  | ⟨0, _⟩ =>
    { vnfs := [1, 2]
      vnfs_nonempty := by decide
      compReq := fun f ↦ if f.val = 0 then 5 else 4
      storReq := fun f ↦ if f.val = 0 then 3 else 1
      execTime := fun _ _ ↦ 1
      execTime_pos := fun _ _ ↦ Nat.zero_lt_one
      delayTol := 15
      delayTol_pos := by decide }
  | _ =>
    { vnfs := [1, 0, 2]
      vnfs_nonempty := by decide
      compReq := fun f ↦ if f.val = 0 then 3 else 4
      storReq := fun f ↦ if f.val = 1 then 3 else 1
      execTime := fun _ _ ↦ 1
      execTime_pos := fun _ _ ↦ Nat.zero_lt_one
      delayTol := 15
      delayTol_pos := by decide }

/-- Three-satellite LSN specification with $V = 3$, $F = 3$, $H = 2$,
$\mathbb{S}_0 \cup \mathbb{S}_1 = \{0, 1, 2\}$, and inter-group ISL periods
$T_{0,1} = 2$, $T_{0,2} = 5$, $T_{1,2} = 3$ ($\tau = 1$). -/
noncomputable def sec6B1Spec : LSNSpec where
  satCount := 3
  satCount_pos := by decide
  vnfCount := 3
  vnfCount_pos := by decide
  sfcCount := 2
  sfcCount_pos := by decide
  compCap := fun _ ↦ 9
  storCap := fun _ ↦ 9
  graph :=
    { links := fun u v ↦
        if u = v then selfLink
        else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then
          periodicWindowLink 1 1 2 (by decide) (by decide)
        else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then
          periodicWindowLink 1 1 5 (by decide) (by decide)
        else periodicWindowLink 1 1 3 (by decide) (by decide)
      diag_active := fun _ _ ↦ by simp
      symm_active := fun u v _ ↦ by fin_cases u <;> fin_cases v <;> rfl }
  chains := sec6B1Chains
  cached := fun _ ↦ ∅
  reqProb := 9 / 10
  requesterProb := fun _ ↦ 1 / 3
  sfcProb := fun _ ↦ 1 / 2
  penaltyCost := 100

/-- Every VNF in `Fin 3` appears in `sec6B1Spec.activeVnfUnion`. -/
lemma sec6B1Spec_activeVnfUnion : sec6B1Spec.activeVnfUnion = Finset.univ := by
  ext f
  simp only [LSNSpec.mem_activeVnfUnion_iff, Finset.mem_univ, iff_true]
  refine ⟨1, ?_⟩
  fin_cases f <;> decide

private def sec6B1StratEquiv :
    SetCachingStrategy sec6B1Spec.activeVnfUnion sec6B1Spec.satCount (fun _ ↦ 2) ≃
      SetCachingStrategy (Finset.univ : Finset (Fin 3)) 3 (fun _ ↦ 2) where
  toFun θ v := ⟨(θ v).1, sec6B1Spec_activeVnfUnion ▸ (θ v).2.1, (θ v).2.2⟩
  invFun θ v := ⟨(θ v).1, sec6B1Spec_activeVnfUnion.symm ▸ (θ v).2.1, (θ v).2.2⟩
  left_inv _ := by ext v f; rfl
  right_inv _ := by ext v f; rfl

private def sec6B1ChoiceEquiv :
    SetCachingStrategy (Finset.univ : Finset (Fin 3)) 3 (fun _ ↦ 2) ≃ (Fin 3 → Fin 3) where
  toFun θ v :=
    if (0 : Fin 3) ∉ (θ v).1 then 0 else if (1 : Fin 3) ∉ (θ v).1 then 1 else 2
  invFun a v :=
    ⟨Finset.univ.erase (a v), Finset.subset_univ _, by simp⟩
  left_inv θ := by
    ext v f
    have hcard : (θ v).1.card = 2 := (θ v).2.2
    have hsub : (θ v).1 ⊆ ({0, 1, 2} : Finset (Fin 3)) := Finset.subset_univ _
    have hmem : (θ v).1 ∈ ({0, 1, 2} : Finset (Fin 3)).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩
    have hcases : ∀ S ∈ ({0, 1, 2} : Finset (Fin 3)).powersetCard 2,
        S = {1, 2} ∨ S = {0, 2} ∨ S = {0, 1} := by decide
    rcases hcases _ hmem with heq | heq | heq <;> dsimp only <;> rw [heq] <;>
      fin_cases f <;> decide
  right_inv a := by
    ext v
    have h012 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases h012 (a v) with h | h | h <;> dsimp only <;> simp only [h] <;> decide

/-- With $3$ satellites, $2$ cache slots per satellite, and candidate VNF universe `Fin 3`, there
are $3^3 = 27$ per-satellite subset caching strategies. -/
theorem card_setCachingStrategy_sec6B1 :
    Fintype.card (SetCachingStrategy sec6B1Spec.activeVnfUnion sec6B1Spec.satCount (fun _ ↦ 2)) =
      27 := by
  rw [card_setCachingStrategy, sec6B1Spec_activeVnfUnion]
  decide

private lemma sec6B1_chain0_vnfSet : (sec6B1Chains 0).vnfSet = {1, 2} := by decide

private lemma sec6B1_chain1_vnfSet : (sec6B1Chains 1).vnfSet = {0, 1, 2} := by decide

/-- Requiring at least one supported SFC's VNF set (`{1, 2}` or `{0, 1, 2}`) to be covered across
the $3$-satellite network excludes the two uniform strategies $(\{1,2\},\{1,2\},\{1,2\})$ and
$(\{1,3\},\{1,3\},\{1,3\})$, leaving $25$ valid caching strategies. -/
theorem card_validSetCachingStrategy_sec6B1 :
    Fintype.card (ValidSetCachingStrategy sec6B1Spec (fun _ ↦ 2)) = 25 := by
  let equivAll := sec6B1StratEquiv.trans sec6B1ChoiceEquiv
  have hiff : ∀ θ : SetCachingStrategy sec6B1Spec.activeVnfUnion sec6B1Spec.satCount (fun _ ↦ 2),
      (∃ h : Fin sec6B1Spec.sfcCount, (sec6B1Spec.chains h).vnfSet ⊆ θ.networkCachedSet) ↔
        ({1, 2} : Finset (Fin 3)) ⊆
          Finset.univ.biUnion (fun v ↦ Finset.univ.erase (equivAll θ v)) := by
    intro θ
    have hnet : θ.networkCachedSet =
        Finset.univ.biUnion (fun v ↦ Finset.univ.erase (equivAll θ v)) := by
      have hleft := equivAll.left_inv θ
      ext f
      have hf := Finset.ext_iff.mp (congrArg SetCachingStrategy.networkCachedSet hleft) f
      exact hf.symm
    rw [hnet]
    constructor
    · rintro ⟨h, hh⟩
      fin_cases h
      · exact sec6B1_chain0_vnfSet.symm.trans_subset hh
      · have hsub01 : ({1, 2} : Finset (Fin 3)) ⊆ {0, 1, 2} := by decide
        exact hsub01.trans (sec6B1_chain1_vnfSet.symm.trans_subset hh)
    · intro h12
      exact ⟨0, sec6B1_chain0_vnfSet.trans_subset h12⟩
  let e : ValidSetCachingStrategy sec6B1Spec (fun _ ↦ 2) ≃
      {a : Fin 3 → Fin 3 //
        ({1, 2} : Finset (Fin 3)) ⊆ Finset.univ.biUnion (fun v ↦ Finset.univ.erase (a v))} :=
    { toFun := fun ⟨θ, hθ⟩ ↦ ⟨equivAll θ, (hiff θ).mp hθ⟩
      invFun := fun ⟨a, ha⟩ ↦
        ⟨equivAll.symm a, by
          have ha' : ({1, 2} : Finset (Fin 3)) ⊆
              Finset.univ.biUnion (fun v ↦ Finset.univ.erase (equivAll (equivAll.symm a) v)) := by
            simpa [equivAll.right_inv a] using ha
          exact (hiff (equivAll.symm a)).mpr ha'⟩
      left_inv := fun ⟨θ, _⟩ ↦ Subtype.ext (equivAll.left_inv θ)
      right_inv := fun ⟨a, _⟩ ↦ Subtype.ext (equivAll.right_inv a) }
  rw [Fintype.card_congr e]
  decide

end Section6B1SearchSpace

section LargeScaleSFCAndZipfPopularity

/-- Nonempty duplicate-free ordered sequences of VNFs drawn from $\mathbb{F} = \mathrm{Fin}\,F$. -/
@[expose] def OrderedVnfSequence (F : ℕ) : Type :=
  {l : List (Fin F) // l ≠ [] ∧ l.Nodup}

/-- Unfolding formula for `OrderedVnfSequence`. -/
lemma orderedVnfSequence_def (F : ℕ) :
    OrderedVnfSequence F = {l : List (Fin F) // l ≠ [] ∧ l.Nodup} := by rfl

private lemma sigma_cc_emb_ext {F : ℕ} {ν₁ ν₂ : Finset.Icc 1 F}
    {e₁ : Fin ν₁.1 ↪ Fin F} {e₂ : Fin ν₂.1 ↪ Fin F}
    (hν : ν₁.1 = ν₂.1) (he : ∀ i : Fin ν₁.1, e₁ i = e₂ ⟨i.1, hν ▸ i.2⟩) :
    (⟨ν₁, e₁⟩ : (ν : Finset.Icc 1 F) × (Fin ν.1 ↪ Fin F)) = ⟨ν₂, e₂⟩ := by
  rcases ν₁ with ⟨n₁, hn₁⟩
  rcases ν₂ with ⟨n₂, hn₂⟩
  dsimp only at hν he
  subst hν
  refine Sigma.ext rfl ?_
  simp only [heq_eq_eq]
  exact DFunLike.ext _ _ he

/-- Canonical bijection between `OrderedVnfSequence F` and pairs $(\nu, \sigma)$ consisting of a
length $\nu \in \{1, \ldots, F\}$ and an injective map
$\sigma : \mathrm{Fin}\,\nu \hookrightarrow \mathrm{Fin}\,F$. -/
def orderedVnfSequenceEquiv (F : ℕ) :
    OrderedVnfSequence F ≃ (ν : Finset.Icc 1 F) × (Fin ν.1 ↪ Fin F) where
  toFun s :=
    have hpos : 1 ≤ s.1.length := List.length_pos_of_ne_nil s.2.1
    have hle : s.1.length ≤ F := by
      simpa using s.2.2.length_le_card
    ⟨⟨s.1.length, Finset.mem_Icc.mpr ⟨hpos, hle⟩⟩,
      ⟨fun i ↦ s.1[i], fun i j hij ↦ (List.nodup_iff_injective_getElem.mp s.2.2) hij⟩⟩
  invFun p :=
    have hpos : 0 < p.1.1 := (Finset.mem_Icc.mp p.1.2).1
    ⟨List.ofFn p.2,
      fun hnil ↦ by
        have hlen := congr_arg List.length hnil
        simp at hlen
        omega,
      List.nodup_ofFn.mpr p.2.injective⟩
  left_inv s := Subtype.ext List.ofFn_getElem
  right_inv p := by
    rcases p with ⟨ν, emb⟩
    refine sigma_cc_emb_ext List.length_ofFn fun i ↦ ?_
    simp

/-- Finite-type instance for `OrderedVnfSequence F` induced by `orderedVnfSequenceEquiv`. -/
noncomputable instance (F : ℕ) : Fintype (OrderedVnfSequence F) :=
  Fintype.ofEquiv _ (orderedVnfSequenceEquiv F).symm

/-- The total number of nonempty duplicate-free ordered VNF sequences over $F$ VNFs equals
$\sum_{\nu=1}^F \nu!\binom{F}{\nu}$. -/
theorem card_orderedVnfSequence (F : ℕ) :
    Fintype.card (OrderedVnfSequence F) =
      ∑ ν ∈ Finset.Icc 1 F, Nat.factorial ν * Nat.choose F ν := by
  rw [Fintype.card_congr (orderedVnfSequenceEquiv F), Fintype.card_sigma]
  simp only [Fintype.card_embedding_eq, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose]
  rw [Finset.sum_coe_sort (Finset.Icc 1 F) (fun ν ↦ Nat.factorial ν * Nat.choose F ν)]

/-- Evaluation of the ordered duplicate-free VNF sequence count at $F = 10$ VNFs:
$\sum_{\nu=1}^{10} \nu!\binom{10}{\nu} = 9864100$. -/
theorem card_orderedVnfSequence_ten :
    Fintype.card (OrderedVnfSequence 10) = 9864100 := by
  rw [card_orderedVnfSequence]
  decide

/-- Zipf VNF popularity distribution $\mathcal{D}_F$ over `Fin F` with skewness parameter $\chi$:
$p_{\chi}(f) = (f + 1)^{-\chi} / \sum_{k=1}^F k^{-\chi}$. -/
noncomputable def zipfVnfProb (F : ℕ) (χ : ℝ) (f : Fin F) : ℝ :=
  ((f.val + 1 : ℕ) : ℝ) ^ (-χ) / finiteZipfNormalizer F χ

/-- Unfolding formula for `zipfVnfProb`. -/
lemma zipfVnfProb_def (F : ℕ) (χ : ℝ) (f : Fin F) :
    zipfVnfProb F χ f =
      ((f.val + 1 : ℕ) : ℝ) ^ (-χ) / finiteZipfNormalizer F χ := by rfl

/-- Exact bridge between `zipfVnfProb` and `TauCeti.Probability.finiteZipfMeasure`. -/
theorem zipfVnfProb_eq_finiteZipfMeasure_real (F : ℕ) (χ : ℝ) (f : Fin F) :
    zipfVnfProb F χ f = (finiteZipfMeasure F χ).real {f.val + 1} := by
  have hmem : f.val + 1 ∈ Finset.Icc 1 F := Finset.mem_Icc.mpr ⟨by omega, f.isLt⟩
  rw [finiteZipfMeasure_real_singleton, ite_eq_left hmem, zipfVnfProb_def]

/-- For every $F > 0$ and $\chi \in \mathbb{R}$, `zipfVnfProb F χ` is a valid probability
distribution (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_zipfVnfProb {F : ℕ} (hF : 0 < F) (χ : ℝ) :
    ProbabilityTheory.IsProbDist (zipfVnfProb F χ) := by
  refine ⟨fun f ↦ div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (finiteZipfNormalizer_nonneg F χ), ?_⟩
  have hnorm_pos : 0 < finiteZipfNormalizer F χ :=
    finiteZipfNormalizer_pos hF χ
  have hsum : (∑ f : Fin F, ((f.val + 1 : ℕ) : ℝ) ^ (-χ)) =
      finiteZipfNormalizer F χ := by
    rw [finiteZipfNormalizer_def]
    refine Finset.sum_bij (fun f _ ↦ f.val + 1)
      (fun f _ ↦ Finset.mem_Icc.mpr ⟨by omega, f.isLt⟩)
      (fun f₁ _ f₂ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨hk1, hkF⟩ := Finset.mem_Icc.mp hk
    refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  simp only [zipfVnfProb_def, ← Finset.sum_div, hsum, div_self hnorm_pos.ne']

/-- Every VNF has strictly positive popularity under `zipfVnfProb`. -/
theorem zipfVnfProb_pos {F : ℕ} (hF : 0 < F) (χ : ℝ) (f : Fin F) :
    0 < zipfVnfProb F χ f :=
  div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
    (finiteZipfNormalizer_pos hF χ)

/-- For $\chi > 0$, `zipfVnfProb F χ` is strictly antitone
($f_1 < f_2 \implies p_\chi(f_2) < p_\chi(f_1)$). -/
theorem zipfVnfProb_strictAnti {F : ℕ} (hF : 0 < F) {χ : ℝ} (hχ : 0 < χ) :
    StrictAnti (zipfVnfProb F χ) := by
  intro f₁ f₂ hlt
  have hnorm_pos : 0 < finiteZipfNormalizer F χ :=
    finiteZipfNormalizer_pos hF χ
  have hbase_pos : (0 : ℝ) < ((f₁.val + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_lt : ((f₁.val + 1 : ℕ) : ℝ) < ((f₂.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_lt_add_right hlt 1
  have hrpow : ((f₂.val + 1 : ℕ) : ℝ) ^ (-χ) < ((f₁.val + 1 : ℕ) : ℝ) ^ (-χ) :=
    Real.rpow_lt_rpow_of_neg hbase_pos hbase_lt (neg_lt_zero.mpr hχ)
  exact div_lt_div_of_pos_right hrpow hnorm_pos

/-- **Zipf skewness concentration**: for $F \ge 2$ and $\chi_1 < \chi_2$, the top-ranked VNF (`0`)
concentrates strictly more probability mass as $\chi$ increases
($p_{\chi_1}(0) < p_{\chi_2}(0)$). -/
theorem zipfVnfProb_top_lt_of_lt {F : ℕ} (hF : 1 < F) {χ₁ χ₂ : ℝ} (hχ : χ₁ < χ₂) :
    zipfVnfProb F χ₁ ⟨0, by omega⟩ < zipfVnfProb F χ₂ ⟨0, by omega⟩ := by
  have hF0 : 0 < F := by omega
  have hnorm1_pos : 0 < TauCeti.Probability.finiteZipfNormalizer F χ₁ :=
    TauCeti.Probability.finiteZipfNormalizer_pos hF0 χ₁
  have hnorm2_pos : 0 < TauCeti.Probability.finiteZipfNormalizer F χ₂ :=
    TauCeti.Probability.finiteZipfNormalizer_pos hF0 χ₂
  have hsplit : ∀ χ : ℝ, TauCeti.Probability.finiteZipfNormalizer F χ =
      1 + ∑ k ∈ Finset.Icc 2 F, (k : ℝ) ^ (-χ) := by
    intro χ
    rw [TauCeti.Probability.finiteZipfNormalizer_def]
    have hinsert : Finset.Icc 1 F = insert 1 (Finset.Icc 2 F) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 F := by simp
    rw [hinsert, Finset.sum_insert hnot]
    simp
  have hsum_lt : (∑ k ∈ Finset.Icc 2 F, (k : ℝ) ^ (-χ₂)) <
      ∑ k ∈ Finset.Icc 2 F, (k : ℝ) ^ (-χ₁) := by
    refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hF⟩, ?_⟩
    · have hk1 : (1 : ℝ) < (k : ℝ) := by
        exact_mod_cast (show 1 < k by have := (Finset.mem_Icc.mp hk).1; omega)
      exact (Real.rpow_lt_rpow_left_iff hk1).mpr (neg_lt_neg hχ) |>.le
    · have h2 : (1 : ℝ) < (2 : ℝ) := by norm_num
      exact (Real.rpow_lt_rpow_left_iff h2).mpr (neg_lt_neg hχ)
  have hnorm_lt : TauCeti.Probability.finiteZipfNormalizer F χ₂ <
      TauCeti.Probability.finiteZipfNormalizer F χ₁ := by
    rw [hsplit χ₂, hsplit χ₁]
    linarith
  simp only [zipfVnfProb_def, zero_add, Nat.cast_one, Real.one_rpow]
  exact one_div_lt_one_div_of_lt hnorm2_pos hnorm_lt

/-- Specialization to $F = 10$, $\chi_1 = 3 / 2$, and $\chi_2 = 4$: the top-ranked VNF (`0`)
has strictly higher popularity at $\chi = 4$ than at $\chi = 3 / 2$. -/
theorem zipfVnfProb_ten_top_one_half_lt_four :
    zipfVnfProb 10 (3 / 2) ⟨0, by decide⟩ < zipfVnfProb 10 4 ⟨0, by decide⟩ :=
  zipfVnfProb_top_lt_of_lt (by decide) (by norm_num)

end LargeScaleSFCAndZipfPopularity

end Papers.arxiv_2409_05025
