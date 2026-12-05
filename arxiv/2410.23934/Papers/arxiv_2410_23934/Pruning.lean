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
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise

/-!
# Structural Pruning Properties for Recursive `C(t)`-PCP Algorithms

This module formalizes the theoretical results from Section 4 (and the `C(1)` uniqueness
property from Section 2.2) of `arXiv:2410.23934` (`main.tex:299-306, 416-518`):

* **Lemma 4.1** (`\label{lem: strict mon rule}`, `main.tex:416-427`): indifference cancellation
  under strictly monotonic operators `⊕`;
* **Proposition 4.2** (`\label{prop: singletons-first}`, `main.tex:434-455`): combining any
  `Γ^(≤)`-satisfying `C(1)` model `H` with any `Γ`-satisfying `C(t)` model `H'` yields a
  `Γ`-satisfying `C(t)` model `H ∘ H'`;
* **Maximal singleton sequences & `C(1)` uniqueness** (`main.tex:299-306`): equivalence of
  cardinality-maximal and inclusion-maximal `Γ^(≤)`-satisfying singleton sequences, uniqueness
  of their support and strictly satisfied statements, and exact `C(1)`-consistency
  characterization;
* **Proposition 4.3** (`\label{cor: pref max singleton sequences}`, `main.tex:460-462`):
  existence of a `Γ`-satisfying `C(t)` model extending any maximal `Γ^(≤)`-satisfying
  singleton sequence;
* **Proposition 4.4** (`\label{prop: conf-set-property}`, `main.tex:480-510`): splicing a
  `Γ^(≤)`-satisfying next level set `B ⊆ C_j` immediately after a shared prefix preserves
  `Γ`-satisfaction (proved for both the spliced model and literal `H ∘ H'`, and preserving
  conflicting-set avoidance);
* **Proposition 4.5** (`\label{cor: conf sets}`, `main.tex:513-518`): characterization of
  conflicting sets `B` that cannot be subsets of any subsequent level set `C_j`.

## Main results

* `Papers.«arxiv-2410.23934».strict_mon_rule_lt` and `strict_mon_rule_equiv`: Lemma 4.1.
* `Papers.«arxiv-2410.23934».singletons_first`: Proposition 4.2.
* `Papers.«arxiv-2410.23934».pref_max_singleton_sequences`: Proposition 4.3.
* `Papers.«arxiv-2410.23934».conf_set_property_splice` and `conf_set_property_combine`:
  Proposition 4.4.
* `Papers.«arxiv-2410.23934».conf_sets`: Proposition 4.5.
-/

public section

namespace Papers.arxiv_2410_23934

universe u v w

variable {A : Type u} {I : Type v} {D : Type w} [LinearOrder D]

/-! ### Lemma 4.1 (`\label{lem: strict mon rule}`, `main.tex:416-427`) -/

/-- **Lemma 4.1 (strict part)** (`\label{lem: strict mon rule}`, `main.tex:416-427`):
Let `⊕` be a strictly monotonic operator, `X ⊆ Y`, and `a ≡_X^⊕ b`. Then
`a ≺_Y^⊕ b ↔ a ≺_{Y \ X}^⊕ b`. -/
theorem strict_mon_rule_lt [DecidableEq I] (S : HCLPStructure A I D) {X Y : Finset I}
    (hXY : X ⊆ Y) {a b : A} (heq : S.levelEquiv X a b) :
    S.levelLt Y a b ↔ S.levelLt (Y \ X) a b := by
  have hunion : Y \ X ∪ X = Y := Finset.sdiff_union_of_subset hXY
  have hdisj : Disjoint (Y \ X) X := disjoint_sdiff_self_left
  rw [HCLPStructure.levelLt_iff_combineSet, HCLPStructure.levelLt_iff_combineSet]
  conv_lhs => rw [← hunion, S.combineSet_union hdisj a, S.combineSet_union hdisj b]
  have heq' : S.combineSet X a = S.combineSet X b :=
    (S.levelEquiv_iff_combineSet X a b).mp heq
  rw [heq']
  exact withBotOp_lt_iff (op := S.op) (fun x y z ↦ S.strictMono_left (x := x) (y := y) (z := z))
    (S.combineSet X b) (S.combineSet_eq_bot_iff_eq_bot (Y \ X) a b)

/-- **Lemma 4.1 (indifference part)** (`\label{lem: strict mon rule}`, `main.tex:416-427`):
Under the same hypotheses `X ⊆ Y` and `a ≡_X^⊕ b`, `a ≡_Y^⊕ b ↔ a ≡_{Y \ X}^⊕ b`. -/
theorem strict_mon_rule_equiv [DecidableEq I] (S : HCLPStructure A I D) {X Y : Finset I}
    (hXY : X ⊆ Y) {a b : A} (heq : S.levelEquiv X a b) :
    S.levelEquiv Y a b ↔ S.levelEquiv (Y \ X) a b := by
  have hlt_ab := strict_mon_rule_lt S hXY heq
  have hlt_ba := strict_mon_rule_lt S hXY (S.levelEquiv_symm heq)
  rw [S.levelEquiv_iff_le_and_le, S.levelEquiv_iff_le_and_le,
    ← not_iff_not, not_and_or, not_and_or]
  simp only [← S.levelLt_iff_not_le]
  exact or_congr hlt_ba hlt_ab

/-- **Lemma 4.1 (non-strict corollary)**: under `X ⊆ Y` and `a ≡_X^⊕ b`,
`a ≼_Y^⊕ b ↔ a ≼_{Y \ X}^⊕ b`. -/
theorem strict_mon_rule_le [DecidableEq I] (S : HCLPStructure A I D) {X Y : Finset I}
    (hXY : X ⊆ Y) {a b : A} (heq : S.levelEquiv X a b) :
    S.levelLe Y a b ↔ S.levelLe (Y \ X) a b := by
  rw [S.levelLe_iff_lt_or_equiv, S.levelLe_iff_lt_or_equiv]
  exact or_congr (strict_mon_rule_lt S hXY heq) (strict_mon_rule_equiv S hXY heq)

/-! ### Prefix-satisfaction helper -/

/-- If `H₁ ++ H₂` satisfies `Γ^(≤)`, then the prefix `H₁` also satisfies `Γ^(≤)`. -/
theorem prefix_satisfiesSet_destrict_of_append {H₁ H₂ : HCLPModel I}
    (hdisj : ∀ C₁ ∈ H₁.levels, ∀ C₂ ∈ H₂.levels, Disjoint C₁ C₂)
    {S : HCLPStructure A I D} {Γ : Set (PrefStmt A)}
    (hsat : (H₁.append H₂ hdisj).SatisfiesSet S (destrict Γ)) :
    H₁.SatisfiesSet S (destrict Γ) := by
  rw [HCLPModel.satisfiesSet_destrict_iff] at hsat ⊢
  intro φ hφ
  have h := (H₁.preceq_append_iff H₂ hdisj S φ.lhs φ.rhs).mp (hsat φ hφ)
  rcases h with hlt | ⟨heq, _⟩
  · exact (H₁.preceq_iff_prec_or_equiv S φ.lhs φ.rhs).mpr (Or.inl hlt)
  · exact (H₁.preceq_iff_prec_or_equiv S φ.lhs φ.rhs).mpr (Or.inr heq)

/-! ### Proposition 4.2 (`\label{prop: singletons-first}`, `main.tex:434-455`) -/

/-- If `H ∈ C(1)` is indifferent on `(a, b)`, then `c(a) = c(b)` for every `c ∈ σ(H)`. -/
theorem eval_eq_of_inClass_one_equiv [DecidableEq I] {S : HCLPStructure A I D}
    {avail : Finset I} {H : HCLPModel I} (hH1 : H.InClassOn avail 1)
    {a b : A} (heq : H.equiv S a b) {c : I} (hc : c ∈ H.support) :
    S.eval c a = S.eval c b := by
  obtain ⟨C, hCmem, hcC⟩ := H.mem_support_iff.mp hc
  have hcard1 : C.card = 1 :=
    le_antisymm (hH1.card_le hCmem) (Finset.one_le_card.mpr ⟨c, hcC⟩)
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
  have hcx : c = x := Finset.mem_singleton.mp hcC
  subst hcx
  have hCeq : S.levelEquiv {c} a b :=
    (HCLPModel.listEquiv_iff_forall S H.levels a b).mp
      ((H.equiv_iff_listEquiv S a b).mp heq) {c} hCmem
  exact (S.levelEquiv_singleton_iff c a b).mp hCeq

/-- **Proposition 4.2 (on arbitrary `avail`)** (`\label{prop: singletons-first}`,
`main.tex:434-455`): Let `1 ≤ t`, `H ∈ C(1)` satisfy `Γ^(≤)`, and `H' ∈ C(t)` satisfy `Γ`.
Then `H ∘ H' ∈ C(t)` satisfies `Γ`, and strictly satisfies every statement strictly satisfied
by `H'`. -/
theorem singletons_first_on [DecidableEq I] {S : HCLPStructure A I D} {avail : Finset I}
    {t : ℕ} (ht : 1 ≤ t) {Γ : Set (PrefStmt A)} {H H' : HCLPModel I}
    (hH1 : H.InClassOn avail 1) (hHsat : H.SatisfiesSet S (destrict Γ))
    (hH't : H'.InClassOn avail t) (hH'sat : H'.SatisfiesSet S Γ) :
    (H.combine H').InClassOn avail t ∧ (H.combine H').SatisfiesSet S Γ ∧
      ∀ φ ∈ Γ, H'.prec S φ.lhs φ.rhs → (H.combine H').prec S φ.lhs φ.rhs := by
  have hcomb_class : (H.combine H').InClassOn avail t :=
    HCLPModel.combine_inClassOn (hH1.mono_bound ht) hH't
  have hsat_and_strict :
      ∀ φ ∈ Γ, (H.combine H').Satisfies S φ ∧
        (H'.prec S φ.lhs φ.rhs → (H.combine H').prec S φ.lhs φ.rhs) := by
    intro φ hφ
    by_cases hHlt : H.prec S φ.lhs φ.rhs
    · have hcomb_lt : (H.combine H').prec S φ.lhs φ.rhs := by
        rw [HCLPModel.prec_iff_listLt, HCLPModel.combine_levels, HCLPModel.listLt_append]
        exact Or.inl ((H.prec_iff_listLt S φ.lhs φ.rhs).mp hHlt)
      exact ⟨(H.combine H').satisfies_of_prec S hcomb_lt, fun _ ↦ hcomb_lt⟩
    · have hHle : H.preceq S φ.lhs φ.rhs :=
        (H.satisfiesSet_destrict_iff S Γ).mp hHsat φ hφ
      have hHeq : H.equiv S φ.lhs φ.rhs :=
        ((H.preceq_iff_prec_or_equiv S φ.lhs φ.rhs).mp hHle).resolve_left hHlt
      have heval_eq : ∀ c ∈ H.support, S.eval c φ.lhs = S.eval c φ.rhs :=
        fun c hc ↦ eval_eq_of_inClass_one_equiv hH1 hHeq hc
      have hlevel_lt : ∀ C : Finset I,
          S.levelLt (C \ H.support) φ.lhs φ.rhs ↔ S.levelLt C φ.lhs φ.rhs := by
        intro C
        have hsub : C ∩ H.support ⊆ C := Finset.inter_subset_left
        have hXeq : S.levelEquiv (C ∩ H.support) φ.lhs φ.rhs :=
          S.levelEquiv_of_forall_eval_eq fun c hc ↦ heval_eq c (Finset.mem_inter.mp hc).2
        have hsdiff : C \ (C ∩ H.support) = C \ H.support := by
          ext c; simp
        rw [← hsdiff]
        exact (strict_mon_rule_lt S hsub hXeq).symm
      have hlevel_eq : ∀ C : Finset I,
          S.levelEquiv (C \ H.support) φ.lhs φ.rhs ↔ S.levelEquiv C φ.lhs φ.rhs := by
        intro C
        have hsub : C ∩ H.support ⊆ C := Finset.inter_subset_left
        have hXeq : S.levelEquiv (C ∩ H.support) φ.lhs φ.rhs :=
          S.levelEquiv_of_forall_eval_eq fun c hc ↦ heval_eq c (Finset.mem_inter.mp hc).2
        have hsdiff : C \ (C ∩ H.support) = C \ H.support := by
          ext c; simp
        rw [← hsdiff]
        exact (strict_mon_rule_equiv S hsub hXeq).symm
      have htail_lt : HCLPModel.listLt S (H'.levels.map (· \ H.support)) φ.lhs φ.rhs ↔
          H'.prec S φ.lhs φ.rhs := by
        rw [H'.prec_iff_listLt]
        exact HCLPModel.listLt_congr S (List.length_map _)
          (fun i ↦ by simpa using hlevel_lt (H'.levels[i.val]'(by simpa using i.isLt)))
          (fun i ↦ by simpa using hlevel_eq (H'.levels[i.val]'(by simpa using i.isLt)))
      have htail_le : HCLPModel.listLe S (H'.levels.map (· \ H.support)) φ.lhs φ.rhs ↔
          H'.preceq S φ.lhs φ.rhs := by
        rw [H'.preceq_iff_listLe]
        exact HCLPModel.listLe_congr S (List.length_map _)
          (fun i ↦ by simpa using hlevel_lt (H'.levels[i.val]'(by simpa using i.isLt)))
          (fun i ↦ by simpa using hlevel_eq (H'.levels[i.val]'(by simpa using i.isLt)))
      have hcomb_lt_iff : (H.combine H').prec S φ.lhs φ.rhs ↔ H'.prec S φ.lhs φ.rhs := by
        rw [HCLPModel.prec_iff_listLt, HCLPModel.combine_levels, HCLPModel.listLt_append,
          ← H.prec_iff_listLt, ← H.equiv_iff_listEquiv, htail_lt]
        simp [hHlt, hHeq]
      have hcomb_le_iff : (H.combine H').preceq S φ.lhs φ.rhs ↔ H'.preceq S φ.lhs φ.rhs := by
        rw [HCLPModel.preceq_iff_listLe, HCLPModel.combine_levels, HCLPModel.listLe_append,
          ← H.prec_iff_listLt, ← H.equiv_iff_listEquiv, htail_le]
        simp [hHlt, hHeq]
      have hH'φ : H'.Satisfies S φ := (H'.satisfiesSet_iff S Γ).mp hH'sat φ hφ
      have hcomb_φ : (H.combine H').Satisfies S φ := by
        rw [HCLPModel.satisfies_iff] at hH'φ ⊢
        split_ifs at hH'φ ⊢
        · exact hcomb_lt_iff.mpr hH'φ
        · exact hcomb_le_iff.mpr hH'φ
      exact ⟨hcomb_φ, hcomb_lt_iff.mpr⟩
  exact ⟨hcomb_class, (HCLPModel.satisfiesSet_iff _ S Γ).mpr fun φ hφ ↦ (hsat_and_strict φ hφ).1,
    fun φ hφ ↦ (hsat_and_strict φ hφ).2⟩

/-- **Proposition 4.2** (`\label{prop: singletons-first}`, `main.tex:434-455`):
If `1 ≤ t`, `H` is a `Γ^(≤)`-satisfying model in `C(1)`, and `H'` is a `Γ`-satisfying model
in `C(t)`, then `H ∘ H'` is a `Γ`-satisfying model in `C(t)`. -/
theorem singletons_first [DecidableEq I] {S : HCLPStructure A I D} {t : ℕ} (ht : 1 ≤ t)
    {Γ : Set (PrefStmt A)} {H H' : HCLPModel I}
    (hH1 : H.InClass S 1) (hHsat : H.SatisfiesSet S (destrict Γ))
    (hH't : H'.InClass S t) (hH'sat : H'.SatisfiesSet S Γ) :
    (H.combine H').InClass S t ∧ (H.combine H').SatisfiesSet S Γ := by
  have h := singletons_first_on ht ((H.inClass_iff_inClassOn S 1).mp hH1) hHsat
    ((H'.inClass_iff_inClassOn S t).mp hH't) hH'sat
  exact ⟨((H.combine H').inClass_iff_inClassOn S t).mpr h.1, h.2.1⟩

/-! ### Maximal Singleton Sequences & `C(1)` Uniqueness (`main.tex:299-306, 460-462`) -/

/-- A model consisting solely of singleton level sets (`|C| = 1` for every level set `C`). -/
def IsSingletonModel (H : HCLPModel I) : Prop :=
  ∀ C ∈ H.levels, C.card = 1

/-- Semantic characterization of `IsSingletonModel`. -/
theorem isSingletonModel_iff (H : HCLPModel I) :
    IsSingletonModel H ↔ ∀ C ∈ H.levels, C.card = 1 := by rfl

/-- For a singleton model `H`, `H.levels.length = H.support.card`. -/
theorem singletonModel_length_eq_support_card [DecidableEq I] {H : HCLPModel I}
    (hsing : IsSingletonModel H) : H.levels.length = H.support.card := by
  have hsupp_eq : H.support = H.levels.foldr (· ∪ ·) (∅ : Finset I) := by
    ext c
    rw [H.mem_support_iff]
    induction H.levels with
    | nil => simp
    | cons C rest ih => simp [ih]
  rw [hsupp_eq]
  have haux : ∀ L : List (Finset I), L.Pairwise Disjoint → (∀ C ∈ L, C.card = 1) →
      L.length = (L.foldr (· ∪ ·) (∅ : Finset I)).card := by
    intro L hdisj hs
    induction L with
    | nil => simp
    | cons C rest ih =>
      rw [List.pairwise_cons] at hdisj
      have hC1 : C.card = 1 := hs C (List.mem_cons_self ..)
      have hdisj_fold : Disjoint C (rest.foldr (· ∪ ·) (∅ : Finset I)) := by
        rw [Finset.disjoint_left]
        intro x hxC hxF
        have hex : ∀ r : List (Finset I), x ∈ r.foldr (· ∪ ·) (∅ : Finset I) →
            ∃ E ∈ r, x ∈ E := by
          intro r
          induction r with
          | nil => simp
          | cons E r' ih2 =>
            intro hx
            rcases Finset.mem_union.mp hx with h | h
            · exact ⟨E, List.mem_cons_self .., h⟩
            · obtain ⟨F, hF, hxF'⟩ := ih2 h
              exact ⟨F, List.mem_cons_of_mem _ hF, hxF'⟩
        obtain ⟨E, hE, hxE⟩ := hex rest hxF
        exact Finset.disjoint_left.mp (hdisj.1 E hE) hxC hxE
      have hih := ih hdisj.2 fun E hE ↦ hs E (List.mem_cons_of_mem _ hE)
      simp only [List.foldr_cons, List.length_cons]
      rw [Finset.card_union_of_disjoint hdisj_fold, hC1, ← hih]
      omega
  exact haux H.levels H.pairwise_disjoint hsing

/-- A `Γ^(≤)`-satisfying singleton sequence on `avail` that has a maximal number of singleton
level sets (`main.tex:460-461`). -/
def IsMaximalSingletonSeq (S : HCLPStructure A I D) (avail : Finset I)
    (Γ : Set (PrefStmt A)) (H : HCLPModel I) : Prop :=
  IsSingletonModel H ∧ H.InClassOn avail 1 ∧ H.SatisfiesSet S (destrict Γ) ∧
    ∀ H' : HCLPModel I, IsSingletonModel H' → H'.InClassOn avail 1 →
      H'.SatisfiesSet S (destrict Γ) → H'.levels.length ≤ H.levels.length

/-- Semantic characterization of `IsMaximalSingletonSeq`. -/
theorem isMaximalSingletonSeq_iff (S : HCLPStructure A I D) (avail : Finset I)
    (Γ : Set (PrefStmt A)) (H : HCLPModel I) :
    IsMaximalSingletonSeq S avail Γ H ↔
      IsSingletonModel H ∧ H.InClassOn avail 1 ∧ H.SatisfiesSet S (destrict Γ) ∧
        ∀ H' : HCLPModel I, IsSingletonModel H' → H'.InClassOn avail 1 →
          H'.SatisfiesSet S (destrict Γ) → H'.levels.length ≤ H.levels.length := by rfl

/-- Inclusion-maximality of a `Γ^(≤)`-satisfying singleton sequence: no remaining evaluation
`c ∈ avail \ σ(H)` can be appended without violating `Γ^(≤)` (`main.tex:300-301, 465`). -/
def IsInclusionMaximalSingletonSeq [DecidableEq I] (S : HCLPStructure A I D)
    (avail : Finset I) (Γ : Set (PrefStmt A)) (H : HCLPModel I) : Prop :=
  IsSingletonModel H ∧ H.InClassOn avail 1 ∧ H.SatisfiesSet S (destrict Γ) ∧
    ∀ c ∈ avail \ H.support, ∀ (hdisj : ∀ C₁ ∈ H.levels,
        ∀ C₂ ∈ (HCLPModel.singletonLevel {c}).levels, Disjoint C₁ C₂),
      ¬ (H.append (HCLPModel.singletonLevel {c}) hdisj).SatisfiesSet S (destrict Γ)

/-- Semantic characterization of `IsInclusionMaximalSingletonSeq`. -/
theorem isInclusionMaximalSingletonSeq_iff [DecidableEq I] (S : HCLPStructure A I D)
    (avail : Finset I) (Γ : Set (PrefStmt A)) (H : HCLPModel I) :
    IsInclusionMaximalSingletonSeq S avail Γ H ↔
      IsSingletonModel H ∧ H.InClassOn avail 1 ∧ H.SatisfiesSet S (destrict Γ) ∧
        ∀ c ∈ avail \ H.support, ∀ (hdisj : ∀ C₁ ∈ H.levels,
            ∀ C₂ ∈ (HCLPModel.singletonLevel {c}).levels, Disjoint C₁ C₂),
          ¬ (H.append (HCLPModel.singletonLevel {c}) hdisj).SatisfiesSet S (destrict Γ) := by rfl

/-- Helper: appending a singleton `{c}` with `c ∉ H.support` is valid. -/
theorem disjoint_singleton_of_notMem_support [DecidableEq I] {H : HCLPModel I} {c : I}
    (hc : c ∉ H.support) :
    ∀ C₁ ∈ H.levels, ∀ C₂ ∈ (HCLPModel.singletonLevel {c}).levels, Disjoint C₁ C₂ := by
  intro C₁ hC₁ C₂ hC₂
  rw [HCLPModel.singletonLevel_levels] at hC₂
  have hC₂eq : C₂ = {c} := List.mem_singleton.mp hC₂
  subst hC₂eq
  rw [Finset.disjoint_singleton_right]
  intro hcC₁
  exact hc (H.mem_support_iff.mpr ⟨C₁, hC₁, hcC₁⟩)

/-- Inclusion-maximal `Γ^(≤)`-satisfying singleton sequences contain the support of every
`Γ^(≤)`-satisfying `C(1)` model on `avail`. -/
theorem support_subset_of_inclusionMaximal [DecidableEq I] {S : HCLPStructure A I D}
    {avail : Finset I} {Γ : Set (PrefStmt A)} {H H' : HCLPModel I}
    (hmax : IsInclusionMaximalSingletonSeq S avail Γ H)
    (hH'1 : H'.InClassOn avail 1) (hH'sat : H'.SatisfiesSet S (destrict Γ)) :
    H'.support ⊆ H.support := by
  rcases hmax with ⟨_, hH1, hHsat, hnoext⟩
  by_contra hnot
  have hcomb_sat : (H.combine H').SatisfiesSet S (destrict Γ) := by
    have hns_idem : ∀ φ : PrefStmt A, φ.toNonStrict.toNonStrict = φ.toNonStrict := fun φ ↦ by
      ext <;> simp
    have hdest : destrict (destrict Γ) = destrict Γ := by
      ext ψ
      simp only [mem_destrict_iff]
      constructor
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
        exact ⟨φ, hφ, (hns_idem φ).symm⟩
      · rintro ⟨φ, hφ, rfl⟩
        exact ⟨φ.toNonStrict, ⟨φ, hφ, rfl⟩, hns_idem φ⟩
    have hHsat' : H.SatisfiesSet S (destrict (destrict Γ)) := by rwa [hdest]
    exact (singletons_first_on le_rfl hH1 hHsat' hH'1 hH'sat).2.1
  let tail : HCLPModel I := {
    levels := (H'.levels.map (· \ H.support)).filter (fun C ↦ decide C.Nonempty)
    pairwise_disjoint :=
      (List.pairwise_map.mpr
        (H'.pairwise_disjoint.imp fun h ↦ h.mono Finset.sdiff_subset Finset.sdiff_subset)).filter _
  }
  have htail_ne : tail.levels ≠ [] := by
    intro hemp
    apply hnot
    intro c hc
    obtain ⟨C', hC'mem, hcC'⟩ := H'.mem_support_iff.mp hc
    by_contra hcH
    have hmem_map : C' \ H.support ∈ H'.levels.map (· \ H.support) :=
      List.mem_map.mpr ⟨C', hC'mem, rfl⟩
    have hmem_flt : C' \ H.support ∈ tail.levels := by
      refine List.mem_filter.mpr ⟨hmem_map, ?_⟩
      exact decide_eq_true ⟨c, Finset.mem_sdiff.mpr ⟨hcC', hcH⟩⟩
    rw [hemp] at hmem_flt
    exact List.not_mem_nil hmem_flt
  cases htail_eq : tail.levels with
  | nil => exact htail_ne htail_eq
  | cons C₀ rest =>
    have hC₀_mem : C₀ ∈ tail.levels := by rw [htail_eq]; exact List.mem_cons_self ..
    have hC₀_flt := List.mem_filter.mp hC₀_mem
    obtain ⟨C', hC'mem, hC₀_eq⟩ := List.mem_map.mp hC₀_flt.1
    have hC₀_ne : C₀.Nonempty := of_decide_eq_true hC₀_flt.2
    have hC₀_card : C₀.card = 1 := by
      have hle : C₀.card ≤ 1 := by
        rw [← hC₀_eq]
        exact (Finset.card_le_card Finset.sdiff_subset).trans (hH'1.card_le hC'mem)
      exact le_antisymm hle (Finset.one_le_card.mpr hC₀_ne)
    obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp hC₀_card
    have hc_mem_sdiff : c ∈ C' \ H.support := by
      rw [hC₀_eq, hcEq]; exact Finset.mem_singleton_self c
    have hc_avail : c ∈ avail \ H.support :=
      Finset.mem_sdiff.mpr ⟨hH'1.subset_avail hC'mem (Finset.mem_sdiff.mp hc_mem_sdiff).1,
        (Finset.mem_sdiff.mp hc_mem_sdiff).2⟩
    have hdisj_c := disjoint_singleton_of_notMem_support (Finset.mem_sdiff.mp hc_avail).2
    refine hnoext c hc_avail hdisj_c ?_
    rw [HCLPModel.satisfiesSet_destrict_iff]
    intro φ hφ
    have hsatφ : (H.combine H').preceq S φ.lhs φ.rhs :=
      ((H.combine H').satisfiesSet_destrict_iff S Γ).mp hcomb_sat φ hφ
    rw [HCLPModel.preceq_iff_listLe, HCLPModel.combine_levels, HCLPModel.listLe_append] at hsatφ
    have htail_le : HCLPModel.listLe S (H.levels ++ C₀ :: rest) φ.lhs φ.rhs := by
      rw [HCLPModel.listLe_append, ← htail_eq]
      rcases hsatφ with hHlt | ⟨hHeq, hmapLe⟩
      · exact Or.inl hHlt
      · refine Or.inr ⟨hHeq, ?_⟩
        exact (HCLPModel.listLe_filter_nonempty S (H'.levels.map (· \ H.support))
          φ.lhs φ.rhs).mpr hmapLe
    rw [HCLPModel.preceq_append_iff, HCLPModel.preceq_singletonLevel_iff,
      HCLPModel.prec_iff_listLt, HCLPModel.equiv_iff_listEquiv]
    rw [HCLPModel.listLe_append, HCLPModel.listLe_cons_iff] at htail_le
    rcases htail_le with hHlt | ⟨hHeq, hC₀lt | ⟨hC₀eq, _⟩⟩
    · exact Or.inl hHlt
    · rw [hcEq] at hC₀lt
      exact Or.inr ⟨hHeq, (S.levelLe_iff_lt_or_equiv {c} φ.lhs φ.rhs).mpr (Or.inl hC₀lt)⟩
    · rw [hcEq] at hC₀eq
      exact Or.inr ⟨hHeq, (S.levelLe_iff_lt_or_equiv {c} φ.lhs φ.rhs).mpr (Or.inr hC₀eq)⟩

/-- Equivalence of cardinality-maximal and inclusion-maximal `Γ^(≤)`-satisfying singleton
sequences (`main.tex:300-306, 460-465`). -/
theorem isMaximalSingletonSeq_iff_inclusion [DecidableEq I] (S : HCLPStructure A I D)
    (avail : Finset I) (Γ : Set (PrefStmt A)) (H : HCLPModel I) :
    IsMaximalSingletonSeq S avail Γ H ↔ IsInclusionMaximalSingletonSeq S avail Γ H := by
  constructor
  · rintro ⟨hsing, hH1, hHsat, hmax⟩
    refine ⟨hsing, hH1, hHsat, fun c hc hdisj hsatExt ↦ ?_⟩
    let Hext := H.append (HCLPModel.singletonLevel {c}) hdisj
    have hsingExt : IsSingletonModel Hext := by
      intro C hC
      rw [HCLPModel.append_levels, HCLPModel.singletonLevel_levels] at hC
      rcases List.mem_append.mp hC with hC | hC
      · exact hsing C hC
      · rw [List.mem_singleton.mp hC]
        exact Finset.card_singleton c
    have hExt1 : Hext.InClassOn avail 1 := by
      refine HCLPModel.append_inClassOn hdisj hH1 ?_
      rw [HCLPModel.singletonLevel_inClassOn_iff]
      exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hc).1, by simp⟩
    have hle := hmax Hext hsingExt hExt1 hsatExt
    have hlen : Hext.levels.length = H.levels.length + 1 := by
      simp [Hext]
    omega
  · intro hinc
    refine ⟨hinc.1, hinc.2.1, hinc.2.2.1, fun H' hsing' hH'1 hH'sat ↦ ?_⟩
    have hsub : H'.support ⊆ H.support :=
      support_subset_of_inclusionMaximal hinc hH'1 hH'sat
    rw [singletonModel_length_eq_support_card hsing',
      singletonModel_length_eq_support_card hinc.1]
    exact Finset.card_le_card hsub

/-- Uniqueness of support for maximal `Γ^(≤)`-satisfying `C(1)` models (`main.tex:304-305`):
all maximal `Γ^(≤)`-satisfying singleton sequences contain the exact same evaluations. -/
theorem maximalSingletonSeq_support_eq [DecidableEq I] {S : HCLPStructure A I D}
    {avail : Finset I} {Γ : Set (PrefStmt A)} {H₁ H₂ : HCLPModel I}
    (h₁ : IsMaximalSingletonSeq S avail Γ H₁) (h₂ : IsMaximalSingletonSeq S avail Γ H₂) :
    H₁.support = H₂.support := by
  have h₁' := (isMaximalSingletonSeq_iff_inclusion S avail Γ H₁).mp h₁
  have h₂' := (isMaximalSingletonSeq_iff_inclusion S avail Γ H₂).mp h₂
  exact Finset.Subset.antisymm
    (support_subset_of_inclusionMaximal h₂' h₁.2.1 h₁.2.2.1)
    (support_subset_of_inclusionMaximal h₁' h₂.2.1 h₂.2.2.1)

/-- Uniqueness of strictly satisfied statements for maximal `Γ^(≤)`-satisfying `C(1)` models
(`main.tex:304-305`): all maximal `Γ^(≤)`-satisfying singleton sequences strictly satisfy the
exact same statements in `Γ`. -/
theorem maximalSingletonSeq_prec_iff {S : HCLPStructure A I D}
    {avail : Finset I} {Γ : Set (PrefStmt A)} {H₁ H₂ : HCLPModel I}
    (h₁ : IsMaximalSingletonSeq S avail Γ H₁) (h₂ : IsMaximalSingletonSeq S avail Γ H₂)
    {φ : PrefStmt A} (hφ : φ ∈ Γ) :
    H₁.prec S φ.lhs φ.rhs ↔ H₂.prec S φ.lhs φ.rhs := by
  classical
  have hsupp : H₁.support = H₂.support := maximalSingletonSeq_support_eq h₁ h₂
  have himp : ∀ {K₁ K₂ : HCLPModel I},
      K₁.InClassOn avail 1 → K₁.SatisfiesSet S (destrict Γ) →
      K₁.support = K₂.support →
      K₂.prec S φ.lhs φ.rhs → K₁.prec S φ.lhs φ.rhs := by
    intro K₁ K₂ hK₁ hK₁sat hsup hK₂lt
    by_contra hnot
    have hK₁le : K₁.preceq S φ.lhs φ.rhs :=
      (K₁.satisfiesSet_destrict_iff S Γ).mp hK₁sat φ hφ
    have hK₁eq : K₁.equiv S φ.lhs φ.rhs :=
      ((K₁.preceq_iff_prec_or_equiv S φ.lhs φ.rhs).mp hK₁le).resolve_left hnot
    have heq_all : ∀ c ∈ K₂.support, S.eval c φ.lhs = S.eval c φ.rhs := fun c hc ↦
      eval_eq_of_inClass_one_equiv hK₁ hK₁eq (hsup ▸ hc)
    have hK₂eq : K₂.equiv S φ.lhs φ.rhs := by
      rw [K₂.equiv_iff_listEquiv, HCLPModel.listEquiv_iff_forall]
      intro C hC
      exact S.levelEquiv_of_forall_eval_eq fun c hc ↦
        heq_all c (K₂.mem_support_iff.mpr ⟨C, hC, hc⟩)
    have hK₂le : K₂.preceq S φ.rhs φ.lhs :=
      ((K₂.equiv_iff_preceq_and_preceq S φ.lhs φ.rhs).mp hK₂eq).2
    exact (K₂.prec_iff_not_preceq S φ.lhs φ.rhs).mp hK₂lt hK₂le
  exact ⟨himp h₂.2.1 h₂.2.2.1 hsupp.symm, himp h₁.2.1 h₁.2.2.1 hsupp⟩

/-- `C(1)`-consistency characterization (`main.tex:302-303`): if `H` is a maximal
`Γ^(≤)`-satisfying singleton sequence on `avail`, then `Γ` is `C(1)`-consistent on `avail`
if and only if `H` satisfies `Γ`. -/
theorem consistentOn_one_iff_of_maximalSingletonSeq {S : HCLPStructure A I D}
    {avail : Finset I} {Γ : Set (PrefStmt A)} {H : HCLPModel I}
    (hmax : IsMaximalSingletonSeq S avail Γ H) :
    S.ConsistentOn avail 1 Γ ↔ H.SatisfiesSet S Γ := by
  classical
  constructor
  · intro hcons
    obtain ⟨H', hH'1, hH'sat⟩ := (S.consistentOn_iff avail 1 Γ).mp hcons
    have hinc := (isMaximalSingletonSeq_iff_inclusion S avail Γ H).mp hmax
    have hsub : H'.support ⊆ H.support :=
      support_subset_of_inclusionMaximal hinc hH'1
        (HCLPModel.satisfiesSet_destrict_of_satisfiesSet hH'sat)
    rw [H.satisfiesSet_iff]
    intro φ hφ
    rw [H.satisfies_iff]
    cases hs : φ.isStrict
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (H.satisfiesSet_destrict_iff S Γ).mp hmax.2.2.1 φ hφ
    · simp only [↓reduceIte]
      have hH'φ := (H'.satisfiesSet_iff S Γ).mp hH'sat φ hφ
      rw [H'.satisfies_iff] at hH'φ
      simp only [hs, ↓reduceIte] at hH'φ
      by_contra hnot
      have hHle : H.preceq S φ.lhs φ.rhs :=
        (H.satisfiesSet_destrict_iff S Γ).mp hmax.2.2.1 φ hφ
      have hHeq : H.equiv S φ.lhs φ.rhs :=
        ((H.preceq_iff_prec_or_equiv S φ.lhs φ.rhs).mp hHle).resolve_left hnot
      have hH'eq : H'.equiv S φ.lhs φ.rhs := by
        rw [H'.equiv_iff_listEquiv, HCLPModel.listEquiv_iff_forall]
        intro C hC
        exact S.levelEquiv_of_forall_eval_eq fun c hc ↦
          eval_eq_of_inClass_one_equiv hmax.2.1 hHeq (hsub (H'.mem_support_iff.mpr ⟨C, hC, hc⟩))
      exact (H'.prec_iff_not_preceq S φ.lhs φ.rhs).mp hH'φ
        ((H'.equiv_iff_preceq_and_preceq S φ.lhs φ.rhs).mp hH'eq).2
  · intro hsat
    exact (S.consistentOn_iff avail 1 Γ).mpr ⟨H, hmax.2.1, hsat⟩

/-! ### Proposition 4.3 (`\label{cor: pref max singleton sequences}`, `main.tex:460-462`) -/

/-- **Proposition 4.3** (`\label{cor: pref max singleton sequences}`, `main.tex:460-462`):
Let `1 ≤ t` and let `H` be a `Γ^(≤)`-satisfying model in `C(1)` consisting of a maximal
number of singleton level sets. If `Γ` is `C(t)`-consistent, then there exists a
`Γ`-satisfying model `H* ∈ C(t)` with `H` as initial sequence (`H.levels <+: H*.levels`). -/
theorem pref_max_singleton_sequences {S : HCLPStructure A I D} {t : ℕ}
    (ht : 1 ≤ t) {Γ : Set (PrefStmt A)} {H : HCLPModel I}
    (hmax : IsMaximalSingletonSeq S S.evals Γ H) (hcons : S.Consistent t Γ) :
    ∃ H' : HCLPModel I, H'.InClass S t ∧ H'.SatisfiesSet S Γ ∧ H.levels <+: H'.levels := by
  classical
  obtain ⟨H₀, hH₀t, hH₀sat⟩ := (S.consistent_iff t Γ).mp hcons
  have hcomb := singletons_first ht ((H.inClass_iff_inClassOn S 1).mpr hmax.2.1)
    hmax.2.2.1 hH₀t hH₀sat
  exact ⟨H.combine H₀, hcomb.1, hcomb.2, H.combine_prefix H₀⟩

/-! ### Proposition 4.4 (`\label{prop: conf-set-property}`, `main.tex:480-510`) -/

/-- The spliced HCLP model `(C_1, ..., C_k, B, C_{k+1}, ..., C_j \ B, ..., C_l)` from
Proposition 4.4 (`main.tex:484`), given prefix `P = (C_1, ..., C_k)`, tail
`T = (C_{k+1}, ..., C_l)`, and a set `B ⊆ T.levels[j]`. -/
def spliceModel [DecidableEq I] (P T : HCLPModel I)
    (hPT : ∀ C₁ ∈ P.levels, ∀ C₂ ∈ T.levels, Disjoint C₁ C₂)
    (B : Finset I) (j : Fin T.levels.length) (hBj : B ⊆ T.levels[j]) : HCLPModel I where
  levels := P.levels ++ B :: T.levels.set j.val (T.levels[j] \ B)
  pairwise_disjoint := by
    have hdisjPB : ∀ C₁ ∈ P.levels, Disjoint C₁ B := fun C₁ hC₁ ↦
      (hPT C₁ hC₁ T.levels[j] (List.getElem_mem j.isLt)).mono_right hBj
    have hdisjBT : ∀ C₂ ∈ T.levels.set j.val (T.levels[j] \ B), Disjoint B C₂ := by
      intro C₂ hC₂
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hC₂
      have hm' : m < T.levels.length := by simpa using hm
      by_cases hmj : m = j.val
      · subst hmj
        simp only [List.getElem_set_self]
        exact disjoint_sdiff_self_right
      · rw [List.getElem_set_ne (Ne.symm hmj)]
        rcases lt_or_gt_of_ne hmj with hlt | hgt
        · exact ((List.pairwise_iff_getElem.mp T.pairwise_disjoint) m j.val hm' j.isLt
            hlt).symm.mono_left hBj
        · exact ((List.pairwise_iff_getElem.mp T.pairwise_disjoint) j.val m j.isLt hm'
            hgt).mono_left hBj
    have hTset_disj : (T.levels.set j.val (T.levels[j] \ B)).Pairwise Disjoint := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      have ha' : a < T.levels.length := by simpa using ha
      have hb' : b < T.levels.length := by simpa using hb
      have horig : Disjoint T.levels[a] T.levels[b] :=
        (List.pairwise_iff_getElem.mp T.pairwise_disjoint) a b ha' hb' hab
      by_cases haj : a = j.val
      · have hbj : b ≠ j.val := by omega
        subst haj
        rw [List.getElem_set_self, List.getElem_set_ne (Ne.symm hbj)]
        exact horig.mono_left Finset.sdiff_subset
      · rw [List.getElem_set_ne (Ne.symm haj)]
        by_cases hbj : b = j.val
        · subst hbj
          rw [List.getElem_set_self]
          exact horig.mono_right Finset.sdiff_subset
        · rw [List.getElem_set_ne (Ne.symm hbj)]
          exact horig
    refine List.pairwise_append.mpr ⟨P.pairwise_disjoint,
      List.pairwise_cons.mpr ⟨hdisjBT, hTset_disj⟩, ?_⟩
    intro C₁ hC₁ C₂ hC₂
    rcases List.mem_cons.mp hC₂ with rfl | hC₂'
    · exact hdisjPB C₁ hC₁
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hC₂'
      have hm' : m < T.levels.length := by simpa using hm
      by_cases hmj : m = j.val
      · subst hmj
        rw [List.getElem_set_self]
        exact (hPT C₁ hC₁ T.levels[j] (List.getElem_mem j.isLt)).mono_right Finset.sdiff_subset
      · rw [List.getElem_set_ne (Ne.symm hmj)]
        exact hPT C₁ hC₁ T.levels[m] (List.getElem_mem hm')

@[simp]
theorem spliceModel_levels [DecidableEq I] (P T : HCLPModel I)
    (hPT : ∀ C₁ ∈ P.levels, ∀ C₂ ∈ T.levels, Disjoint C₁ C₂)
    (B : Finset I) (j : Fin T.levels.length) (hBj : B ⊆ T.levels[j]) :
    (spliceModel P T hPT B j hBj).levels =
      P.levels ++ B :: T.levels.set j.val (T.levels[j] \ B) := by rfl

/-- **Proposition 4.4 (spliced model & conflicting-set avoidance)**
(`\label{prop: conf-set-property}`, `main.tex:480-510`):
Let `H = P ++ [B]` be a `Γ^(≤)`-satisfying model in `C(t)` on `avail`, and let `H' = P ++ T`
be a `Γ`-satisfying model in `C(t)` on `avail` with `B ⊆ T.levels[j]`. Then the spliced model
`P ++ [B] ++ T.set j (T[j] \ B)` is a `Γ`-satisfying model in `C(t)` on `avail`, and every
level set in its suffix `T.set j (T[j] \ B)` is a subset of some level set in `T`. -/
theorem conf_set_property_splice [DecidableEq I] {S : HCLPStructure A I D} {avail : Finset I}
    {t : ℕ} {Γ : Set (PrefStmt A)} {P T : HCLPModel I} {B : Finset I}
    (hPB : ∀ C₁ ∈ P.levels, ∀ C₂ ∈ (HCLPModel.singletonLevel B).levels, Disjoint C₁ C₂)
    (hPT : ∀ C₁ ∈ P.levels, ∀ C₂ ∈ T.levels, Disjoint C₁ C₂)
    (j : Fin T.levels.length) (hBj : B ⊆ T.levels[j])
    (hHt : (P.append (HCLPModel.singletonLevel B) hPB).InClassOn avail t)
    (hHsat : (P.append (HCLPModel.singletonLevel B) hPB).SatisfiesSet S (destrict Γ))
    (hH't : (P.append T hPT).InClassOn avail t)
    (hH'sat : (P.append T hPT).SatisfiesSet S Γ) :
    (spliceModel P T hPT B j hBj).InClassOn avail t ∧
      (spliceModel P T hPT B j hBj).SatisfiesSet S Γ ∧
      ∀ C ∈ T.levels.set j.val (T.levels[j] \ B), ∃ C' ∈ T.levels, C ⊆ C' := by
  let H := P.append (HCLPModel.singletonLevel B) hPB
  let H' := P.append T hPT
  let Hspl := spliceModel P T hPT B j hBj
  have hH_levels : H.levels = P.levels ++ [B] := by
    simp [H]
  have hH'_levels : H'.levels = P.levels ++ T.levels := by
    simp [H']
  have hsubT : ∀ C ∈ T.levels.set j.val (T.levels[j] \ B), ∃ C' ∈ T.levels, C ⊆ C' := by
    intro C hC
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hC
    have hm' : m < T.levels.length := by simpa using hm
    by_cases hmj : m = j.val
    · subst hmj
      rw [List.getElem_set_self]
      exact ⟨T.levels[j], List.getElem_mem j.isLt, Finset.sdiff_subset⟩
    · rw [List.getElem_set_ne (Ne.symm hmj)]
      exact ⟨T.levels[m], List.getElem_mem hm', Finset.Subset.rfl⟩
  have hspl_class : Hspl.InClassOn avail t := by
    rw [HCLPModel.inClassOn_iff]
    refine ⟨fun C hC ↦ ?_, fun C hC ↦ ?_⟩
    · rw [spliceModel_levels] at hC
      rcases List.mem_append.mp hC with hC | hC
      · exact hH't.subset_avail (hH'_levels.symm ▸ List.mem_append_left _ hC)
      · rcases List.mem_cons.mp hC with rfl | hC'
        · exact hHt.subset_avail
            (hH_levels.symm ▸ List.mem_append_right _ (List.mem_singleton_self C))
        · obtain ⟨C', hC'T, hCC'⟩ := hsubT C hC'
          exact hCC'.trans (hH't.subset_avail (hH'_levels.symm ▸ List.mem_append_right _ hC'T))
    · rw [spliceModel_levels] at hC
      rcases List.mem_append.mp hC with hC | hC
      · exact hH't.card_le (hH'_levels.symm ▸ List.mem_append_left _ hC)
      · rcases List.mem_cons.mp hC with rfl | hC'
        · exact hHt.card_le (hH_levels.symm ▸ List.mem_append_right _ (List.mem_singleton_self C))
        · obtain ⟨C', hC'T, hCC'⟩ := hsubT C hC'
          exact (Finset.card_le_card hCC').trans
            (hH't.card_le (hH'_levels.symm ▸ List.mem_append_right _ hC'T))
  have hspl_sat : Hspl.SatisfiesSet S Γ := by
    rw [HCLPModel.satisfiesSet_iff]
    intro φ hφ
    have hHspl_levels : Hspl.levels =
        (P.levels ++ [B]) ++ T.levels.set j.val (T.levels[j] \ B) := by
      simp [Hspl, List.append_assoc]
    by_cases hHlt : H.prec S φ.lhs φ.rhs
    · have hspl_lt : Hspl.prec S φ.lhs φ.rhs := by
        rw [HCLPModel.prec_iff_listLt, hHspl_levels, HCLPModel.listLt_append]
        have hHlt' : HCLPModel.listLt S (P.levels ++ [B]) φ.lhs φ.rhs :=
          hH_levels ▸ (H.prec_iff_listLt S φ.lhs φ.rhs).mp hHlt
        exact Or.inl hHlt'
      exact Hspl.satisfies_of_prec S hspl_lt
    · have hHle : H.preceq S φ.lhs φ.rhs :=
        (H.satisfiesSet_destrict_iff S Γ).mp hHsat φ hφ
      have hHeq : H.equiv S φ.lhs φ.rhs :=
        ((H.preceq_iff_prec_or_equiv S φ.lhs φ.rhs).mp hHle).resolve_left hHlt
      have hPBeq : HCLPModel.listEquiv S P.levels φ.lhs φ.rhs ∧
          S.levelEquiv B φ.lhs φ.rhs := by
        have h := (H.equiv_iff_listEquiv S φ.lhs φ.rhs).mp hHeq
        simp only [hH_levels, HCLPModel.listEquiv_append, HCLPModel.listEquiv_cons_iff,
          HCLPModel.listEquiv_nil_iff, and_true] at h
        exact h
      have hPlt : ¬ HCLPModel.listLt S P.levels φ.lhs φ.rhs := by
        intro hP
        apply hHlt
        rw [HCLPModel.prec_iff_listLt, hH_levels, HCLPModel.listLt_append]
        exact Or.inl hP
      have hset_lt : ∀ (i : Fin (T.levels.set j.val (T.levels[j] \ B)).length),
          S.levelLt (T.levels.set j.val (T.levels[j] \ B))[i] φ.lhs φ.rhs ↔
            S.levelLt (T.levels[i.val]'(by simpa using i.isLt)) φ.lhs φ.rhs := by
        intro i
        have hi' : i.val < T.levels.length := by simpa using i.isLt
        by_cases hij : i.val = j.val
        · have hget : (T.levels.set j.val (T.levels[j] \ B))[i] = T.levels[j] \ B := by
            simp [hij]
          have hget2 : T.levels[i.val]'hi' = T.levels[j] := by simp [hij]
          rw [hget, hget2]
          exact (strict_mon_rule_lt S hBj hPBeq.2).symm
        · have hget : (T.levels.set j.val (T.levels[j] \ B))[i] = T.levels[i.val]'hi' :=
            List.getElem_set_ne (Ne.symm hij) i.isLt
          rw [hget]
      have hset_eq : ∀ (i : Fin (T.levels.set j.val (T.levels[j] \ B)).length),
          S.levelEquiv (T.levels.set j.val (T.levels[j] \ B))[i] φ.lhs φ.rhs ↔
            S.levelEquiv (T.levels[i.val]'(by simpa using i.isLt)) φ.lhs φ.rhs := by
        intro i
        have hi' : i.val < T.levels.length := by simpa using i.isLt
        by_cases hij : i.val = j.val
        · have hget : (T.levels.set j.val (T.levels[j] \ B))[i] = T.levels[j] \ B := by
            simp [hij]
          have hget2 : T.levels[i.val]'hi' = T.levels[j] := by simp [hij]
          rw [hget, hget2]
          exact (strict_mon_rule_equiv S hBj hPBeq.2).symm
        · have hget : (T.levels.set j.val (T.levels[j] \ B))[i] = T.levels[i.val]'hi' :=
            List.getElem_set_ne (Ne.symm hij) i.isLt
          rw [hget]
      have hT_lt_iff : HCLPModel.listLt S (T.levels.set j.val (T.levels[j] \ B)) φ.lhs φ.rhs ↔
          HCLPModel.listLt S T.levels φ.lhs φ.rhs :=
        HCLPModel.listLt_congr S (by simp) hset_lt hset_eq
      have hT_le_iff : HCLPModel.listLe S (T.levels.set j.val (T.levels[j] \ B)) φ.lhs φ.rhs ↔
          HCLPModel.listLe S T.levels φ.lhs φ.rhs :=
        HCLPModel.listLe_congr S (by simp) hset_lt hset_eq
      have h1 : ¬ HCLPModel.listLt S (P.levels ++ [B]) φ.lhs φ.rhs :=
        hH_levels ▸ (H.prec_iff_listLt S φ.lhs φ.rhs).not.mp hHlt
      have h2 : HCLPModel.listEquiv S (P.levels ++ [B]) φ.lhs φ.rhs :=
        hH_levels ▸ (H.equiv_iff_listEquiv S φ.lhs φ.rhs).mp hHeq
      have hspl_lt_iff : Hspl.prec S φ.lhs φ.rhs ↔ H'.prec S φ.lhs φ.rhs := by
        rw [HCLPModel.prec_iff_listLt, hHspl_levels,
          HCLPModel.listLt_append S (P.levels ++ [B]),
          H'.prec_iff_listLt, hH'_levels, HCLPModel.listLt_append S P.levels T.levels, hT_lt_iff]
        simp only [h1, h2, hPlt, hPBeq.1, false_or, true_and]
      have hspl_le_iff : Hspl.preceq S φ.lhs φ.rhs ↔ H'.preceq S φ.lhs φ.rhs := by
        rw [HCLPModel.preceq_iff_listLe, hHspl_levels,
          HCLPModel.listLe_append S (P.levels ++ [B]),
          H'.preceq_iff_listLe, hH'_levels, HCLPModel.listLe_append S P.levels T.levels, hT_le_iff]
        simp only [h1, h2, hPlt, hPBeq.1, false_or, true_and]
      have hH'φ : H'.Satisfies S φ := (H'.satisfiesSet_iff S Γ).mp hH'sat φ hφ
      rw [HCLPModel.satisfies_iff] at hH'φ ⊢
      split_ifs at hH'φ ⊢
      · exact hspl_lt_iff.mpr hH'φ
      · exact hspl_le_iff.mpr hH'φ
  exact ⟨hspl_class, hspl_sat, hsubT⟩

/-- **Proposition 4.4 (literal `H ∘ H'` form)** (`\label{prop: conf-set-property}`,
`main.tex:480-510`): In the setting of `conf_set_property_splice`, the literal combination
`H ∘ H'` equals the spliced model up to `P.levels.length` empty sets (from `C_i \ σ(H) = ∅`
for `C_i ∈ P`), hence induces the exact same weak order and is a `Γ`-satisfying model in
`C(t)`. -/
theorem conf_set_property_combine [DecidableEq I] {S : HCLPStructure A I D} {avail : Finset I}
    {t : ℕ} {Γ : Set (PrefStmt A)} {P T : HCLPModel I} {B : Finset I}
    (hPB : ∀ C₁ ∈ P.levels, ∀ C₂ ∈ (HCLPModel.singletonLevel B).levels, Disjoint C₁ C₂)
    (hPT : ∀ C₁ ∈ P.levels, ∀ C₂ ∈ T.levels, Disjoint C₁ C₂)
    (j : Fin T.levels.length) (hBj : B ⊆ T.levels[j])
    (hHt : (P.append (HCLPModel.singletonLevel B) hPB).InClassOn avail t)
    (hHsat : (P.append (HCLPModel.singletonLevel B) hPB).SatisfiesSet S (destrict Γ))
    (hH't : (P.append T hPT).InClassOn avail t)
    (hH'sat : (P.append T hPT).SatisfiesSet S Γ) :
    ((P.append (HCLPModel.singletonLevel B) hPB).combine (P.append T hPT)).InClassOn avail t ∧
      ((P.append (HCLPModel.singletonLevel B) hPB).combine (P.append T hPT)).SatisfiesSet S Γ := by
  let H := P.append (HCLPModel.singletonLevel B) hPB
  let H' := P.append T hPT
  let Hspl := spliceModel P T hPT B j hBj
  have hspl := conf_set_property_splice hPB hPT j hBj hHt hHsat hH't hH'sat
  have hcomb_class : (H.combine H').InClassOn avail t := HCLPModel.combine_inClassOn hHt hH't
  have hPmap : P.levels.map (· \ H.support) = List.replicate P.levels.length ∅ := by
    refine List.ext_getElem (by simp) fun m hm1 hm2 ↦ ?_
    simp only [List.getElem_map, List.getElem_replicate]
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact H.subset_support_of_mem (by
      simp only [H, HCLPModel.append_levels]
      exact List.mem_append_left _ (List.getElem_mem (by simpa using hm1)))
  have hTmap : T.levels.map (· \ H.support) = T.levels.set j.val (T.levels[j] \ B) := by
    refine List.ext_getElem (by simp) fun m hm1 hm2 ↦ ?_
    have hm' : m < T.levels.length := by simpa using hm1
    have hHsupp : H.support = P.support ∪ B := by
      simp [H, HCLPModel.append_support]
    have hdisjPm : Disjoint T.levels[m] P.support := by
      rw [Finset.disjoint_right]
      intro c hcP hcT
      obtain ⟨C₁, hC₁, hcC₁⟩ := P.mem_support_iff.mp hcP
      exact Finset.disjoint_left.mp (hPT C₁ hC₁ T.levels[m] (List.getElem_mem hm')) hcC₁ hcT
    simp only [List.getElem_map]
    by_cases hmj : m = j.val
    · subst hmj
      rw [List.getElem_set_self]
      ext c
      simp only [Finset.mem_sdiff, hHsupp, Finset.mem_union, not_or]
      exact ⟨fun ⟨hcT, _, hcB⟩ ↦ ⟨hcT, hcB⟩,
        fun ⟨hcT, hcB⟩ ↦ ⟨hcT, fun hcP ↦ Finset.disjoint_left.mp hdisjPm hcT hcP, hcB⟩⟩
    · rw [List.getElem_set_ne (Ne.symm hmj) hm2]
      have hdisjBm : Disjoint T.levels[m] B := by
        rcases lt_or_gt_of_ne hmj with hlt | hgt
        · exact ((List.pairwise_iff_getElem.mp T.pairwise_disjoint) m j.val hm' j.isLt
            hlt).mono_right hBj
        · exact ((List.pairwise_iff_getElem.mp T.pairwise_disjoint) j.val m j.isLt hm'
            hgt).symm.mono_right hBj
      have hdisjH : Disjoint T.levels[m] H.support := by
        rw [hHsupp]
        exact Finset.disjoint_union_right.mpr ⟨hdisjPm, hdisjBm⟩
      exact Finset.sdiff_eq_self_of_disjoint hdisjH
  have hrem : (H.combine H').removeEmpty.levels = Hspl.removeEmpty.levels := by
    simp only [HCLPModel.removeEmpty_levels, HCLPModel.combine_levels, H, H', Hspl,
      HCLPModel.append_levels, HCLPModel.singletonLevel_levels, spliceModel_levels,
      List.map_append, hPmap, hTmap, List.filter_append, List.filter_cons]
    have hrep_empty : (List.replicate P.levels.length (∅ : Finset I)).filter
        (fun C ↦ decide C.Nonempty) = [] := by
      induction P.levels.length with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih]
    rw [hrep_empty]
    by_cases hB : B.Nonempty <;> simp [hB]
  have hcomb_sat : (H.combine H').SatisfiesSet S Γ := by
    rw [← HCLPModel.satisfiesSet_removeEmpty_iff, HCLPModel.satisfiesSet_iff]
    intro φ hφ
    have hspl_φ := (HCLPModel.satisfiesSet_removeEmpty_iff Hspl S Γ).mpr hspl.2.1
    have hφ' := (HCLPModel.satisfiesSet_iff _ S Γ).mp hspl_φ φ hφ
    rw [HCLPModel.satisfies_iff, HCLPModel.prec_iff_listLt, HCLPModel.preceq_iff_listLe, hrem]
    rw [HCLPModel.satisfies_iff, HCLPModel.prec_iff_listLt, HCLPModel.preceq_iff_listLe] at hφ'
    exact hφ'
  exact ⟨hcomb_class, hcomb_sat⟩

/-! ### Proposition 4.5 (`\label{cor: conf sets}`, `main.tex:513-518`) -/

/-- **Proposition 4.5 (conflicting sets avoiding an existing family `confSets`)**:
If `H = P ++ [B]` is a `Γ^(≤)`-satisfying model in `C(t)` on `avail`, and there is no
`Γ`-satisfying extension `P ++ [B] ++ R` in `C(t)` on `avail` whose tail `R` avoids all sets
in `confSets`, then for every `Γ`-satisfying model `H' = P ++ T` in `C(t)` on `avail` whose
tail `T` avoids `confSets`, no level set `C ∈ T.levels` contains `B`. -/
theorem conf_sets_avoiding {S : HCLPStructure A I D} {avail : Finset I}
    {t : ℕ} {Γ : Set (PrefStmt A)} {P : HCLPModel I} {B : Finset I}
    (confSets : Finset (Finset I))
    (hPB : ∀ C₁ ∈ P.levels, ∀ C₂ ∈ (HCLPModel.singletonLevel B).levels, Disjoint C₁ C₂)
    (hHt : (P.append (HCLPModel.singletonLevel B) hPB).InClassOn avail t)
    (hHsat : (P.append (HCLPModel.singletonLevel B) hPB).SatisfiesSet S (destrict Γ))
    (hnoext : ∀ (R : HCLPModel I)
        (hdisj : ∀ C₁ ∈ (P.append (HCLPModel.singletonLevel B) hPB).levels,
          ∀ C₂ ∈ R.levels, Disjoint C₁ C₂),
        ((P.append (HCLPModel.singletonLevel B) hPB).append R hdisj).InClassOn avail t →
        (∀ C ∈ R.levels, ∀ K ∈ confSets, ¬ (K ⊆ C)) →
        ¬ ((P.append (HCLPModel.singletonLevel B) hPB).append R hdisj).SatisfiesSet S Γ)
    {T : HCLPModel I} (hPT : ∀ C₁ ∈ P.levels, ∀ C₂ ∈ T.levels, Disjoint C₁ C₂)
    (hH't : (P.append T hPT).InClassOn avail t)
    (hH'sat : (P.append T hPT).SatisfiesSet S Γ)
    (hTavoid : ∀ C ∈ T.levels, ∀ K ∈ confSets, ¬ (K ⊆ C)) :
    ∀ C ∈ T.levels, ¬ (B ⊆ C) := by
  classical
  intro C hCT hBC
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hCT
  let j : Fin T.levels.length := ⟨idx, hidx⟩
  have hspl := conf_set_property_splice hPB hPT j hBC hHt hHsat hH't hH'sat
  let R : HCLPModel I := {
    levels := T.levels.set j.val (T.levels[j] \ B)
    pairwise_disjoint := by
      have hpw := (spliceModel P T hPT B j hBC).pairwise_disjoint
      rw [spliceModel_levels, List.pairwise_append] at hpw
      exact (List.pairwise_cons.mp hpw.2.1).2
  }
  have hdisjR : ∀ C₁ ∈ (P.append (HCLPModel.singletonLevel B) hPB).levels,
      ∀ C₂ ∈ R.levels, Disjoint C₁ C₂ := by
    have hpw := (spliceModel P T hPT B j hBC).pairwise_disjoint
    rw [spliceModel_levels] at hpw
    have hpw' : ((P.levels ++ [B]) ++ R.levels).Pairwise Disjoint := by
      simpa [R] using hpw
    intro C₁ hC₁ C₂ hC₂
    rw [HCLPModel.append_levels, HCLPModel.singletonLevel_levels] at hC₁
    exact (List.pairwise_append.mp hpw').2.2 C₁ hC₁ C₂ hC₂
  have heq_levels : ((P.append (HCLPModel.singletonLevel B) hPB).append R hdisjR).levels =
      (spliceModel P T hPT B j hBC).levels := by
    simp [R]
  have hR_class :
      ((P.append (HCLPModel.singletonLevel B) hPB).append R hdisjR).InClassOn avail t := by
    rw [HCLPModel.inClassOn_iff, heq_levels]
    exact (HCLPModel.inClassOn_iff _ avail t).mp hspl.1
  have hR_sat :
      ((P.append (HCLPModel.singletonLevel B) hPB).append R hdisjR).SatisfiesSet S Γ := by
    rw [HCLPModel.satisfiesSet_iff]
    intro φ hφ
    have hφ' := (HCLPModel.satisfiesSet_iff _ S Γ).mp hspl.2.1 φ hφ
    rw [HCLPModel.satisfies_iff, HCLPModel.prec_iff_listLt, HCLPModel.preceq_iff_listLe,
      heq_levels]
    rw [HCLPModel.satisfies_iff, HCLPModel.prec_iff_listLt, HCLPModel.preceq_iff_listLe] at hφ'
    exact hφ'
  have hR_avoid : ∀ D ∈ R.levels, ∀ K ∈ confSets, ¬ (K ⊆ D) := by
    intro D hD K hK hKD
    obtain ⟨C', hC'T, hDC'⟩ := hspl.2.2 D hD
    exact hTavoid C' hC'T K hK (hKD.trans hDC')
  exact hnoext R hdisjR hR_class hR_avoid hR_sat

/-- **Proposition 4.5** (`\label{cor: conf sets}`, `main.tex:513-518`):
Let `H = (C_1, ..., C_k, B)` be a `Γ^(≤)`-satisfying HCLP model in `C(t)`. If there exists
no `Γ`-satisfying extension `(C_1, ..., C_k, B, C_{k+1}, ..., C_l)` of `H` in `C(t)`, then
for every `Γ`-satisfying HCLP model `H' = (C_1, ..., C_k, C_{k+1}, ..., C_l)` in `C(t)`,
`B ⊈ C_j` for all `k + 1 ≤ j ≤ l`. -/
theorem conf_sets {S : HCLPStructure A I D} {t : ℕ}
    {Γ : Set (PrefStmt A)} {P : HCLPModel I} {B : Finset I}
    (hPB : ∀ C₁ ∈ P.levels, ∀ C₂ ∈ (HCLPModel.singletonLevel B).levels, Disjoint C₁ C₂)
    (hHt : (P.append (HCLPModel.singletonLevel B) hPB).InClass S t)
    (hHsat : (P.append (HCLPModel.singletonLevel B) hPB).SatisfiesSet S (destrict Γ))
    (hnoext : ∀ (R : HCLPModel I)
        (hdisj : ∀ C₁ ∈ (P.append (HCLPModel.singletonLevel B) hPB).levels,
          ∀ C₂ ∈ R.levels, Disjoint C₁ C₂),
        ((P.append (HCLPModel.singletonLevel B) hPB).append R hdisj).InClass S t →
        ¬ ((P.append (HCLPModel.singletonLevel B) hPB).append R hdisj).SatisfiesSet S Γ)
    {T : HCLPModel I} (hPT : ∀ C₁ ∈ P.levels, ∀ C₂ ∈ T.levels, Disjoint C₁ C₂)
    (hH't : (P.append T hPT).InClass S t)
    (hH'sat : (P.append T hPT).SatisfiesSet S Γ) :
    ∀ C ∈ T.levels, ¬ (B ⊆ C) :=
  conf_sets_avoiding (∅ : Finset (Finset I)) hPB
    ((HCLPModel.inClass_iff_inClassOn _ S t).mp hHt) hHsat
    (fun R hdisj hR _ ↦ hnoext R hdisj ((HCLPModel.inClass_iff_inClassOn _ S t).mpr hR))
    hPT ((HCLPModel.inClass_iff_inClassOn _ S t).mp hH't) hH'sat
    (fun _ _ _ hK ↦ absurd hK (by simp))

end Papers.arxiv_2410_23934
