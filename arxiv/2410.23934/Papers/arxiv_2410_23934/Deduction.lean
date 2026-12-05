module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne-Marie George, Nic Wilson, Barry
   O'Sullivan, "Towards Fast Algorithms for the Preference Consistency Problem Based on
   Hierarchical Models", arXiv:2410.23934, https://arxiv.org/abs/2410.23934. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23934.Defs

/-!
# Preference Consistency and Deduction Duality

This module formalizes the preference consistency and deduction results from Section 2.2 of
`arXiv:2410.23934` (`main.tex:262-308`):

* Empty-model satisfaction of non-strict statements and non-satisfaction of strict statements
  (`main.tex:265-266`);
* Monotonicity of `C(t)`-consistency in the level-size bound `t` (`main.tex:267-269`);
* **Proposition 2.5** (`\label{pr:basic-cons-deduction}`, `main.tex:294-297`): mutual
  expressibility of the Preference Deduction Problem (`C(t)`-PDP) and the Preference
  Consistency Problem (`C(t)`-PCP).

## Main results

* `Papers.«arxiv-2410.23934».consistent_of_nonstrict`: any set of non-strict preference
  statements is `C(t)`-consistent (witnessed by the empty model).
* `Papers.«arxiv-2410.23934».consistent_mono`: if `s ≤ t` and `Γ` is `C(s)`-consistent,
  then `Γ` is `C(t)`-consistent.
* `Papers.«arxiv-2410.23934».deduction_iff_inconsistent`: Proposition 2.5
  (`pr:basic-cons-deduction`), showing `C(t)`-deduction of `φ` from `Γ` is equivalent to
  `C(t)`-inconsistency of `Γ ∪ {¬φ}`.
-/

public section

namespace Papers.arxiv_2410_23934

universe u v w

variable {A : Type u} {I : Type v} {D : Type w} [LinearOrder D]

/-- The empty HCLP model `H = ()` satisfies every non-strict preference statement
(`main.tex:265`). -/
theorem empty_satisfies_le (S : HCLPStructure A I D) (a b : A) :
    (HCLPModel.empty : HCLPModel I).Satisfies S (PrefStmt.le a b) := by
  simp

/-- The empty HCLP model `H = ()` never satisfies a strict preference statement
(`main.tex:265`). -/
theorem empty_not_satisfies_lt (S : HCLPStructure A I D) (a b : A) :
    ¬ (HCLPModel.empty : HCLPModel I).Satisfies S (PrefStmt.lt a b) := by
  simp

/-- Any set of non-strict preference statements is `C(t)`-consistent on `avail`
(`main.tex:266`). -/
theorem consistentOn_of_nonstrict (S : HCLPStructure A I D) (avail : Finset I) (t : ℕ)
    {Γ : Set (PrefStmt A)} (hΓ : ∀ φ ∈ Γ, φ.isStrict = false) :
    S.ConsistentOn avail t Γ := by
  rw [HCLPStructure.consistentOn_iff]
  refine ⟨HCLPModel.empty, HCLPModel.empty_inClassOn avail t, ?_⟩
  rw [HCLPModel.satisfiesSet_iff]
  intro φ hφ
  rw [HCLPModel.satisfies_iff, hΓ φ hφ]
  simp

/-- Any set of non-strict preference statements is `C(t)`-consistent (`main.tex:266`). -/
theorem consistent_of_nonstrict (S : HCLPStructure A I D) (t : ℕ)
    {Γ : Set (PrefStmt A)} (hΓ : ∀ φ ∈ Γ, φ.isStrict = false) :
    S.Consistent t Γ :=
  (S.consistent_iff_consistentOn t Γ).mpr (consistentOn_of_nonstrict S S.evals t hΓ)

/-- The non-strict relaxation `Γ^(≤)` of any set of preference statements is always
`C(t)`-consistent (`main.tex:266`). -/
theorem consistent_destrict (S : HCLPStructure A I D) (t : ℕ) (Γ : Set (PrefStmt A)) :
    S.Consistent t (destrict Γ) := by
  refine consistent_of_nonstrict S t ?_
  intro ψ hψ
  obtain ⟨φ, _, rfl⟩ := mem_destrict_iff.mp hψ
  exact PrefStmt.toNonStrict_isStrict φ

/-- Monotonicity of `C(t)`-consistency in the level-size bound: if `s ≤ t` and `Γ` is
`C(s)`-consistent on `avail`, then `Γ` is `C(t)`-consistent on `avail` (`main.tex:267`). -/
theorem consistentOn_mono {S : HCLPStructure A I D} {avail : Finset I} {s t : ℕ}
    {Γ : Set (PrefStmt A)} (h : S.ConsistentOn avail s Γ) (hst : s ≤ t) :
    S.ConsistentOn avail t Γ := by
  obtain ⟨H, hH, hsat⟩ := (S.consistentOn_iff avail s Γ).mp h
  exact (S.consistentOn_iff avail t Γ).mpr ⟨H, hH.mono_bound hst, hsat⟩

/-- Monotonicity of `C(t)`-consistency: if `s ≤ t` and `Γ` is `C(s)`-consistent, then `Γ` is
`C(t)`-consistent (`main.tex:267-269`). In particular, lexicographic (`C(1)`) consistency
implies `C(t)`-consistency for all `t ≥ 1`. -/
theorem consistent_mono {S : HCLPStructure A I D} {s t : ℕ} {Γ : Set (PrefStmt A)}
    (h : S.Consistent s Γ) (hst : s ≤ t) : S.Consistent t Γ :=
  (S.consistent_iff_consistentOn t Γ).mpr
    (consistentOn_mono ((S.consistent_iff_consistentOn s Γ).mp h) hst)

/-- The `C(t)`-Preference Deduction relation (`main.tex:289`): `φ` is deduced from `Γ` if
every `Γ`-satisfying HCLP model in `C(t)` also satisfies `φ`. -/
def Deduces (S : HCLPStructure A I D) (t : ℕ) (Γ : Set (PrefStmt A)) (φ : PrefStmt A) : Prop :=
  ∀ H : HCLPModel I, H.InClass S t → H.SatisfiesSet S Γ → H.Satisfies S φ

/-- Semantic characterization of `Deduces`. -/
theorem deduces_iff (S : HCLPStructure A I D) (t : ℕ) (Γ : Set (PrefStmt A)) (φ : PrefStmt A) :
    Deduces S t Γ φ ↔
      ∀ H : HCLPModel I, H.InClass S t → H.SatisfiesSet S Γ → H.Satisfies S φ := by rfl

/-- **Proposition 2.5** (`\label{pr:basic-cons-deduction}`, `main.tex:294-297`):
`H ⊨^⊕ φ` for all `H ∈ C(t)` with `H ⊨^⊕ Γ` if and only if `Γ ∪ {¬φ}` is
`C(t)`-inconsistent. -/
theorem deduction_iff_inconsistent (S : HCLPStructure A I D) (t : ℕ)
    (Γ : Set (PrefStmt A)) (φ : PrefStmt A) :
    Deduces S t Γ φ ↔ ¬ S.Consistent t (Γ ∪ {φ.neg}) := by
  rw [deduces_iff, S.consistent_iff]
  constructor
  · rintro hded ⟨H, hH, hsat⟩
    rw [HCLPModel.satisfiesSet_iff] at hsat
    have hΓ : H.SatisfiesSet S Γ :=
      (H.satisfiesSet_iff S Γ).mpr fun ψ hψ ↦ hsat ψ (Or.inl hψ)
    have hneg : H.Satisfies S φ.neg := hsat φ.neg (Or.inr rfl)
    exact (H.satisfies_neg_iff S φ).mp hneg (hded H hH hΓ)
  · intro hincons H hH hΓ
    by_contra hnot
    refine hincons ⟨H, hH, (H.satisfiesSet_iff S _).mpr fun ψ hψ ↦ ?_⟩
    rcases hψ with hψ | rfl
    · exact (H.satisfiesSet_iff S Γ).mp hΓ ψ hψ
    · exact (H.satisfies_neg_iff S φ).mpr hnot

/-- Converse mutual expressibility of PCP via PDP (`main.tex:292`): `Γ` is `C(t)`-inconsistent
if and only if every irreflexive strict statement `a < a` is deduced from `Γ`. -/
theorem inconsistent_iff_deduces_self_lt (S : HCLPStructure A I D) (t : ℕ)
    (Γ : Set (PrefStmt A)) (a : A) :
    ¬ S.Consistent t Γ ↔ Deduces S t Γ (PrefStmt.lt a a) := by
  rw [S.consistent_iff, deduces_iff]
  constructor
  · intro hincons H hH hΓ
    exact absurd ⟨H, hH, hΓ⟩ hincons
  · rintro hded ⟨H, hH, hΓ⟩
    have hlt : H.prec S a a := (H.satisfies_lt_iff S a a).mp (hded H hH hΓ)
    exact (H.toWeakRanking S).prefers_irrefl a ((H.toWeakRanking_prefers_iff S a a).mpr hlt)

end Papers.arxiv_2410_23934
