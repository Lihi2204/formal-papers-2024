module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery Isaev, "A Constructive Approach to
   Complete Spaces", arXiv:2412.20835 (v1), https://arxiv.org/abs/2412.20835. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Directed
public import Mathlib.Topology.MetricSpace.Cauchy
public import Papers.arxiv_2412_20835.Category
public import Papers.arxiv_2412_20835.Filters

/-!
# Sequential Limits, Directed Nets, and Uniform Function Families in Cover Spaces

This module formalizes sequential and directed net convergence in precover and cover spaces under
standard Lean axioms:
- the cofinal uniform cover structure on `ℕ`, extended natural numbers $\mathbb{N}_\infty$ as
  binary sequences with at most one `1`, the equivalence between regular Cauchy filters on `ℕ` and
  `ExtendedNat`, and Cauchy sequences in precover spaces;
- directed sets (`Preorder` with upper bounds for finite subsets), the cofinal precover structure
  `DirectedPrecover I` and its reflected cover space `DirectedCover I`, net convergence
  `ConvergesInCover`, net limits `IsCoverNetLimit`, and characterizations of net convergence in
  cover, uniform, and metric spaces;
- characterization of Cauchy covers of directed products `DirectedPrecover I × X`, cover maps
  `DirectedCover I × X → Y` representing uniformly convergent families of cover maps into cover,
  uniform, and metric spaces, and cover-space series convergence on `ℝ`.

Completion-extension corollaries on `CoverCompletion` and extended real limits live in
`Limits.lean`.

## Main declarations

- `Papers.«arxiv-2412.20835».natCofinalUniformCoverStructure`,
  `Papers.«arxiv-2412.20835».NatCofinalCover`: cofinal uniform cover structure and cover space on
  `ℕ`.
- `Papers.«arxiv-2412.20835».ExtendedNat`,
  `Papers.«arxiv-2412.20835».regularCauchyFilterNatEquivExtendedNat`: extended natural numbers
  $\mathbb{N}_\infty$ and their bijection with regular Cauchy filters on `NatCofinalCover`.
- `Papers.«arxiv-2412.20835».IsCoverCauchySeq`,
  `Papers.«arxiv-2412.20835».isCoverCauchySeq_iff_isCoverMap`,
  `Papers.«arxiv-2412.20835».MetricCover.isCoverCauchySeq_iff_cauchySeq`: Cauchy sequences in
  precover spaces and their cover-map and metric characterizations.
- `Papers.«arxiv-2412.20835».DirectedPrecover`, `Papers.«arxiv-2412.20835».DirectedCover`,
  `Papers.«arxiv-2412.20835».ConvergesInCover`, `Papers.«arxiv-2412.20835».IsCoverNetLimit`,
  `Papers.«arxiv-2412.20835».convergesInCover_iff`: directed precover and cover structures, net
  convergence, net limits, and Cauchy-cover, uniform, and metric characterizations.
- `Papers.«arxiv-2412.20835».DirectedPrecover.isCauchyCover_prod_iff`,
  `Papers.«arxiv-2412.20835».isCoverMap_directedCover_prod_iff`,
  `Papers.«arxiv-2412.20835».UniformCover.isCoverMap_directedCover_prod_iff`,
  `Papers.«arxiv-2412.20835».MetricCover.isCoverMap_directedCover_prod_iff`,
  `Papers.«arxiv-2412.20835».SeriesConvergesInCover`: Cauchy covers of `I × X`, uniform
  convergence of directed families of cover maps, and cover-space series convergence.

## Source correspondence

Corresponds to Section 10 (`\label{sec:limits}`, lines 2438–2736 of `cover-spaces.tex` in
`arXiv:2412.20835v1`):
- Uniform structure on `ℕ`, $\mathbb{N}_\infty$, regular Cauchy filters on `ℕ`, and Cauchy
  sequences: lines 2448–2496.
- Directed sets, directed precover/cover structures, net convergence, net limits, and
  `conv-char` / uniform / metric characterizations: lines 2500–2550.
- Directed product Cauchy covers (`\label{lem:dir-prod-char}`), function-family convergence
  (`\label{prop:func-conv-char}`, uniform characterization, `\label{cor:func-conv-metric-char}`),
  and real series convergence: lines 2551–2736.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_20835

open Filter Set Topology

universe u v w

/-! ### Uniform cover structure on `ℕ`, extended naturals, and Cauchy sequences -/

/-- Cofinal uniform cover structure on `ℕ`: a set cover `C` of `ℕ` is uniform if some member
`U ∈ C` contains a tail `Set.Ici N = {n : ℕ | N ≤ n}`. -/
def natCofinalUniformCoverStructure : UniformCoverStructure ℕ where
  uniformCovers := {C : Set (Set ℕ) | IsSetCover C ∧ ∃ N : ℕ, ∃ U ∈ C, Set.Ici N ⊆ U}
  isSetCover_of_mem _ hC := hC.1
  univ_singleton_mem := ⟨isSetCover_singleton_univ ℕ, 0, Set.univ, rfl, subset_univ _⟩
  mem_of_refines _ _ hC hCD := by
    obtain ⟨N, U, hUC, hNU⟩ := hC.2
    obtain ⟨V, hVD, hUV⟩ := hCD hUC
    exact ⟨hC.1.of_refines hCD, N, V, hVD, hNU.trans hUV⟩
  inter_mem_of_mem C D hC hD := by
    refine ⟨isSetCover_iff.mpr fun n ↦ ?_, ?_⟩
    · obtain ⟨U, hUC, hnU⟩ := mem_sUnion_of_isSetCover hC.1 n
      obtain ⟨V, hVD, hnV⟩ := mem_sUnion_of_isSetCover hD.1 n
      exact ⟨U ∩ V, ⟨U, hUC, V, hVD, rfl⟩, hnU, hnV⟩
    · obtain ⟨N₁, U, hUC, hN₁⟩ := hC.2
      obtain ⟨N₂, V, hVD, hN₂⟩ := hD.2
      refine ⟨max N₁ N₂, U ∩ V, ⟨U, hUC, V, hVD, rfl⟩, fun n hn ↦ ?_⟩
      exact ⟨hN₁ ((le_max_left N₁ N₂).trans hn), hN₂ ((le_max_right N₁ N₂).trans hn)⟩
  exists_star_refinement C hC := by
    obtain ⟨hCcov, N, U0, hU0, hNU0⟩ := hC
    let D : Set (Set ℕ) := {S : Set ℕ | S = Set.Ici N ∨ ∃ k < N, S = {k}}
    have hDcov : IsSetCover D := isSetCover_iff.mpr fun n ↦ by
      by_cases hn : N ≤ n
      · exact ⟨Set.Ici N, Or.inl rfl, hn⟩
      · exact ⟨{n}, Or.inr ⟨n, Nat.lt_of_not_ge hn, rfl⟩, rfl⟩
    refine ⟨D, ⟨hDcov, N, Set.Ici N, Or.inl rfl, Subset.rfl⟩, ?_⟩
    rintro V (rfl | ⟨k, hkN, rfl⟩)
    · refine ⟨U0, hU0, ?_⟩
      rintro W (rfl | ⟨m, hmN, rfl⟩) hWV
      · exact hNU0
      · obtain ⟨x, rfl, hxN⟩ := hWV
        exact False.elim ((Nat.not_le_of_lt hmN) hxN)
    · obtain ⟨Uk, hUkC, hkUk⟩ := mem_sUnion_of_isSetCover hCcov k
      refine ⟨Uk, hUkC, ?_⟩
      rintro W (rfl | ⟨m, _, rfl⟩) hWV
      · obtain ⟨x, hxN, rfl⟩ := hWV
        exact False.elim ((Nat.not_le_of_lt hkN) hxN)
      · obtain ⟨x, rfl, hxk⟩ := hWV
        rw [mem_singleton_iff] at hxk
        subst hxk
        exact singleton_subset_iff.mpr hkUk

/-- Membership characterization for `natCofinalUniformCoverStructure.uniformCovers`. -/
@[simp]
theorem mem_natCofinalUniformCoverStructure_uniformCovers_iff {C : Set (Set ℕ)} :
    C ∈ natCofinalUniformCoverStructure.uniformCovers ↔
      IsSetCover C ∧ ∃ N : ℕ, ∃ U ∈ C, Set.Ici N ⊆ U :=
  Iff.rfl

/-- Membership characterization for `natCofinalUniformCoverStructure`. -/
theorem mem_natCofinalUniformCoverStructure_iff {C : Set (Set ℕ)} :
    C ∈ natCofinalUniformCoverStructure ↔ IsSetCover C ∧ ∃ N : ℕ, ∃ U ∈ C, Set.Ici N ⊆ U :=
  Iff.rfl

/-- The precover closure of `natCofinalUniformCoverStructure.uniformCovers` equals itself, since
cofinal covers on `ℕ` are already closed under dependent pairwise intersections. -/
theorem precoverClosure_natCofinalUniformCoverStructure :
    precoverClosure natCofinalUniformCoverStructure.uniformCovers =
      natCofinalUniformCoverStructure.uniformCovers := by
  apply Subset.antisymm _ (subset_precoverClosure _)
  intro C hC
  induction hC with
  | of_mem h => exact h
  | univ_singleton => exact natCofinalUniformCoverStructure.univ_singleton_mem
  | of_refines _ hCD ih => exact natCofinalUniformCoverStructure.mem_of_refines ih hCD
  | inter D _ _ ihC ihD =>
    refine ⟨isSetCover_iff.mpr fun n ↦ ?_, ?_⟩
    · obtain ⟨U, hUC, hnU⟩ := mem_sUnion_of_isSetCover ihC.1 n
      obtain ⟨V, hVD, hnV⟩ := mem_sUnion_of_isSetCover (ihD U hUC).1 n
      exact ⟨U ∩ V, ⟨U, hUC, V, hVD, rfl⟩, hnU, hnV⟩
    · obtain ⟨N₁, U, hUC, hN₁⟩ := ihC.2
      obtain ⟨N₂, V, hVD, hN₂⟩ := (ihD U hUC).2
      refine ⟨max N₁ N₂, U ∩ V, ⟨U, hUC, V, hVD, rfl⟩, fun n hn ↦ ?_⟩
      exact ⟨hN₁ ((le_max_left N₁ N₂).trans hn), hN₂ ((le_max_right N₁ N₂).trans hn)⟩

/-- Type wrapper equipping `ℕ` with the cover space structure induced by
`natCofinalUniformCoverStructure`. -/
def NatCofinalCover : Type := ℕ

/-- Canonical equivalence between `ℕ` and `NatCofinalCover`. -/
def NatCofinalCover.of : ℕ ≃ NatCofinalCover := Equiv.refl ℕ

/-- Cover space instance on `NatCofinalCover` generated by cofinal covers of `ℕ`. -/
instance : CoverSpace NatCofinalCover := natCofinalUniformCoverStructure.toCoverSpace

/-- Characterization of Cauchy covers in `NatCofinalCover`: a family `C` is a Cauchy cover if and
only if it covers `NatCofinalCover` and contains a tail `NatCofinalCover.of '' Set.Ici N`. -/
@[simp]
theorem NatCofinalCover.isCauchyCover_iff {C : Set (Set NatCofinalCover)} :
    IsCauchyCover C ↔ IsSetCover C ∧ ∃ N : ℕ, ∃ U ∈ C, NatCofinalCover.of '' Set.Ici N ⊆ U := by
  change C ∈ precoverClosure natCofinalUniformCoverStructure.uniformCovers ↔ _
  rw [precoverClosure_natCofinalUniformCoverStructure]
  have himg : ∀ N : ℕ, (NatCofinalCover.of '' Set.Ici N : Set NatCofinalCover) = Set.Ici N :=
    fun N ↦ Set.ext fun y ↦ ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩
  simp only [himg]
  rfl

/-- An extended natural number $x \in \mathbb{N}_\infty$, represented as a binary sequence
`digits : ℕ → Fin 2` taking the value `1` at most once. -/
@[ext]
structure ExtendedNat where
  /-- Binary digit sequence $x_n \in \{0, 1\}$. -/
  digits : ℕ → Fin 2
  /-- At most one index has digit equal to `1`. -/
  atMostOne : ∀ ⦃m n : ℕ⦄, digits m = 1 → digits n = 1 → m = n

/-- Every digit of an `ExtendedNat` is either `0` or `1`. -/
theorem ExtendedNat.digits_eq_zero_or_one (x : ExtendedNat) (n : ℕ) :
    x.digits n = 0 ∨ x.digits n = 1 := by
  rcases x.digits n with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- A digit of an `ExtendedNat` is `0` if and only if it is not `1`. -/
theorem ExtendedNat.digits_eq_zero_iff (x : ExtendedNat) (n : ℕ) :
    x.digits n = 0 ↔ x.digits n ≠ 1 := by
  rcases x.digits_eq_zero_or_one n with h | h <;> simp [h]

/-- Embedding of a natural number `n : ℕ` into `ExtendedNat` as the sequence with a single `1` at
index `n`. -/
def ExtendedNat.ofNat (n : ℕ) : ExtendedNat where
  digits k := if k = n then 1 else 0
  atMostOne m k hm hk := by
    split_ifs at hm hk with hmn hkn <;> simp_all

/-- Digit evaluation for `ExtendedNat.ofNat`. -/
@[simp]
theorem ExtendedNat.digits_ofNat (n k : ℕ) :
    (ExtendedNat.ofNat n).digits k = if k = n then 1 else 0 := rfl

/-- The point at infinity $\infty \in \mathbb{N}_\infty$, given by the all-zero binary
sequence. -/
def ExtendedNat.infty : ExtendedNat where
  digits _ := 0
  atMostOne _ _ hm _ := by cases hm

/-- Digit evaluation for `ExtendedNat.infty`. -/
@[simp]
theorem ExtendedNat.digits_infty (k : ℕ) : ExtendedNat.infty.digits k = 0 := rfl

/-- Canonical map $\mathbb{N} \amalg \{\infty\} \to \mathbb{N}_\infty$ sending `some n` to
`ExtendedNat.ofNat n` and `none` to `ExtendedNat.infty`. -/
def ExtendedNat.ofOption : Option ℕ → ExtendedNat
  | some n => ExtendedNat.ofNat n
  | none => ExtendedNat.infty

/-- `ExtendedNat.ofOption` sends `some n` to `ExtendedNat.ofNat n`. -/
@[simp]
theorem ExtendedNat.ofOption_some (n : ℕ) :
    ExtendedNat.ofOption (some n) = ExtendedNat.ofNat n := rfl

/-- `ExtendedNat.ofOption` sends `none` to `ExtendedNat.infty`. -/
@[simp]
theorem ExtendedNat.ofOption_none : ExtendedNat.ofOption none = ExtendedNat.infty := rfl

/-- `ExtendedNat.ofNat` is injective. -/
theorem ExtendedNat.ofNat_injective : Function.Injective ExtendedNat.ofNat := by
  intro m n h
  have hm : (ExtendedNat.ofNat m).digits m = 1 := by simp
  rw [h, ExtendedNat.digits_ofNat] at hm
  split_ifs at hm with hmn <;> simp_all

/-- `ExtendedNat.ofNat n` is distinct from `ExtendedNat.infty`. -/
theorem ExtendedNat.ofNat_ne_infty (n : ℕ) : ExtendedNat.ofNat n ≠ ExtendedNat.infty := by
  intro h
  have hn : (ExtendedNat.ofNat n).digits n = 1 := by simp
  rw [h, ExtendedNat.digits_infty] at hn
  cases hn

/-- The canonical map `Option ℕ → ExtendedNat` is injective. -/
theorem ExtendedNat.ofOption_injective : Function.Injective ExtendedNat.ofOption
  | some _, some _, h => congrArg some (ExtendedNat.ofNat_injective h)
  | some n, none, h => False.elim (ExtendedNat.ofNat_ne_infty n h)
  | none, some n, h => False.elim (ExtendedNat.ofNat_ne_infty n h.symm)
  | none, none, _ => rfl

/-- Classical equivalence between `Option ℕ` and `ExtendedNat`. -/
noncomputable def ExtendedNat.ofOptionEquiv : Option ℕ ≃ ExtendedNat := by
  classical
  refine
    { toFun := ExtendedNat.ofOption
      invFun := fun x ↦ if h : ∃ n : ℕ, x.digits n = 1 then some h.choose else none
      left_inv := ?_
      right_inv := ?_ }
  · rintro (_ | n)
    · simp only [ExtendedNat.ofOption_none, ExtendedNat.digits_infty, zero_ne_one, exists_false,
        ↓reduceDIte]
    · dsimp only [ExtendedNat.ofOption_some]
      split_ifs with hex
      · congr 1
        exact (ExtendedNat.ofNat n).atMostOne hex.choose_spec (by simp)
      · exact False.elim (hex ⟨n, by simp⟩)
  · intro x
    dsimp only
    split_ifs with hex
    · rw [ExtendedNat.ofOption_some]
      apply ExtendedNat.ext
      funext k
      rw [ExtendedNat.digits_ofNat]
      split_ifs with hkn
      · exact hkn ▸ hex.choose_spec.symm
      · rw [eq_comm, x.digits_eq_zero_iff]
        intro hk1
        exact hkn (x.atMostOne hk1 hex.choose_spec)
    · rw [ExtendedNat.ofOption_none]
      apply ExtendedNat.ext
      funext k
      rw [ExtendedNat.digits_infty, eq_comm, x.digits_eq_zero_iff]
      exact fun hk1 ↦ hex ⟨k, hk1⟩

/-- Characterization of Cauchy filters on `NatCofinalCover`: a filter `F` is Cauchy if and only if
`F` is proper and for every `N : ℕ`, either `{n} ∈ F` for some `n < N` or the tail `[N, ∞)` lies
in `F`. -/
theorem NatCofinalCover.isCauchyFilter_iff {F : Filter NatCofinalCover} :
    IsCauchyFilter F ↔ IsProperFilter F ∧
      ∀ N : ℕ, (∃ n < N, {NatCofinalCover.of n} ∈ F) ∨ NatCofinalCover.of '' Set.Ici N ∈ F := by
  rw [Papers.arxiv_2412_20835.isCauchyFilter_iff]
  refine and_congr_right fun _ ↦ ⟨fun hF N ↦ ?_, fun hF C hC ↦ ?_⟩
  · let D : Set (Set NatCofinalCover) :=
      {S | S = NatCofinalCover.of '' Set.Ici N ∨ ∃ n < N, S = {NatCofinalCover.of n}}
    have hD : IsCauchyCover D := by
      rw [NatCofinalCover.isCauchyCover_iff]
      refine ⟨isSetCover_iff.mpr fun x ↦ ?_, N, NatCofinalCover.of '' Set.Ici N, Or.inl rfl,
        Subset.rfl⟩
      by_cases hx : N ≤ NatCofinalCover.of.symm x
      · exact ⟨NatCofinalCover.of '' Set.Ici N, Or.inl rfl,
          NatCofinalCover.of.symm x, hx, by simp⟩
      · exact ⟨{x}, Or.inr ⟨NatCofinalCover.of.symm x, Nat.lt_of_not_ge hx, by simp⟩, rfl⟩
    obtain ⟨U, rfl | ⟨n, hnN, rfl⟩, hUF⟩ := hF D hD
    · exact Or.inr hUF
    · exact Or.inl ⟨n, hnN, hUF⟩
  · rw [NatCofinalCover.isCauchyCover_iff] at hC
    obtain ⟨hCcov, N, U0, hU0, hNU0⟩ := hC
    rcases hF N with ⟨n, _, hnF⟩ | hNF
    · obtain ⟨U, hUC, hnU⟩ := mem_sUnion_of_isSetCover hCcov (NatCofinalCover.of n)
      exact ⟨U, hUC, mem_of_superset hnF (singleton_subset_iff.mpr hnU)⟩
    · exact ⟨U0, hU0, mem_of_superset hNF hNU0⟩

/-- Binary digit invariant $s(F) \in \mathbb{N}_\infty$ of a Cauchy filter `F` on
`NatCofinalCover`, with `n`-th digit `1` when `{n} ∈ F` and `0` otherwise. -/
noncomputable def natCauchyFilterToExtendedNat
    (F : CauchyFilter NatCofinalCover) : ExtendedNat := by
  classical
  exact
    { digits := fun n ↦ if {NatCofinalCover.of n} ∈ F then 1 else 0
      atMostOne := fun m n hm hn ↦ by
        split_ifs at hm hn with hmF hnF
        · obtain ⟨x, hxm, hxn⟩ := F.isProperFilter (inter_mem hmF hnF)
          exact NatCofinalCover.of.injective (hxm.symm.trans hxn)
        · cases hn
        · cases hm
        · cases hm }

/-- Digit evaluation for `natCauchyFilterToExtendedNat`: digit `n` is `1` iff `{n} ∈ F`. -/
@[simp]
theorem natCauchyFilterToExtendedNat_digits_eq_one_iff
    (F : CauchyFilter NatCofinalCover) (n : ℕ) :
    (natCauchyFilterToExtendedNat F).digits n = 1 ↔ {NatCofinalCover.of n} ∈ F := by
  classical
  change (if {NatCofinalCover.of n} ∈ F then (1 : Fin 2) else 0) = 1 ↔ _
  split_ifs with h <;> simp [h]

/-- Digit `n` of `natCauchyFilterToExtendedNat F` is `0` iff `{n} ∉ F`. -/
@[simp]
theorem natCauchyFilterToExtendedNat_digits_eq_zero_iff
    (F : CauchyFilter NatCofinalCover) (n : ℕ) :
    (natCauchyFilterToExtendedNat F).digits n = 0 ↔ {NatCofinalCover.of n} ∉ F := by
  rw [(natCauchyFilterToExtendedNat F).digits_eq_zero_iff,
    not_iff_not, natCauchyFilterToExtendedNat_digits_eq_one_iff]

/-- Underlying filter $f(x)$ on `NatCofinalCover` associated to an extended natural number
`x : ExtendedNat`. -/
def ExtendedNat.toNatFilter (x : ExtendedNat) : Filter NatCofinalCover where
  sets := {U : Set NatCofinalCover |
    (∃ n : ℕ, NatCofinalCover.of n ∈ U ∧ x.digits n = 1) ∨
      (∃ N : ℕ, NatCofinalCover.of '' Set.Ici N ⊆ U ∧ ∀ n < N, x.digits n = 0)}
  univ_sets := Or.inr ⟨0, subset_univ _, fun _ h ↦ by omega⟩
  sets_of_superset hU hUV := by
    rcases hU with ⟨n, hnU, hxn⟩ | ⟨N, hNU, hx0⟩
    · exact Or.inl ⟨n, hUV hnU, hxn⟩
    · exact Or.inr ⟨N, hNU.trans hUV, hx0⟩
  inter_sets {U V} hU hV := by
    rcases hU with ⟨m, hmU, hxm⟩ | ⟨N₁, hN₁U, hx0₁⟩
    · rcases hV with ⟨n, hnV, hxn⟩ | ⟨N₂, hN₂V, hx0₂⟩
      · have hmn := x.atMostOne hxm hxn
        subst hmn
        exact Or.inl ⟨m, ⟨hmU, hnV⟩, hxm⟩
      · have hmN₂ : N₂ ≤ m := by
          by_contra hlt
          have h0 := hx0₂ m (Nat.lt_of_not_ge hlt)
          rw [hxm] at h0
          cases h0
        exact Or.inl ⟨m, ⟨hmU, hN₂V ⟨m, hmN₂, rfl⟩⟩, hxm⟩
    · rcases hV with ⟨n, hnV, hxn⟩ | ⟨N₂, hN₂V, hx0₂⟩
      · have hnN₁ : N₁ ≤ n := by
          by_contra hlt
          have h0 := hx0₁ n (Nat.lt_of_not_ge hlt)
          rw [hxn] at h0
          cases h0
        exact Or.inl ⟨n, ⟨hN₁U ⟨n, hnN₁, rfl⟩, hnV⟩, hxn⟩
      · refine Or.inr ⟨max N₁ N₂, fun z ⟨k, hk, hkz⟩ ↦ ?_, fun k hk ↦ ?_⟩
        · subst hkz
          exact ⟨hN₁U ⟨k, (le_max_left N₁ N₂).trans hk, rfl⟩,
            hN₂V ⟨k, (le_max_right N₁ N₂).trans hk, rfl⟩⟩
        · rcases lt_max_iff.mp hk with hk₁ | hk₂
          · exact hx0₁ k hk₁
          · exact hx0₂ k hk₂

/-- Membership characterization for `ExtendedNat.toNatFilter`. -/
@[simp]
theorem ExtendedNat.mem_toNatFilter_iff {x : ExtendedNat} {U : Set NatCofinalCover} :
    U ∈ x.toNatFilter ↔
      (∃ n : ℕ, NatCofinalCover.of n ∈ U ∧ x.digits n = 1) ∨
        (∃ N : ℕ, NatCofinalCover.of '' Set.Ici N ⊆ U ∧ ∀ n < N, x.digits n = 0) :=
  Iff.rfl

/-- For every `x : ExtendedNat`, `x.toNatFilter` is a Cauchy filter on `NatCofinalCover`. -/
theorem ExtendedNat.isCauchyFilter_toNatFilter (x : ExtendedNat) :
    IsCauchyFilter x.toNatFilter := by
  rw [NatCofinalCover.isCauchyFilter_iff]
  refine ⟨isProperFilter_iff.mpr fun U hU ↦ ?_, fun N ↦ ?_⟩
  · rcases hU with ⟨n, hnU, _⟩ | ⟨M, hMU, _⟩
    · exact ⟨NatCofinalCover.of n, hnU⟩
    · exact ⟨NatCofinalCover.of M, hMU ⟨M, mem_Ici.mpr (le_refl M), rfl⟩⟩
  · by_cases hex : ∃ n < N, x.digits n = 1
    · obtain ⟨n, hnN, hxn⟩ := hex
      exact Or.inl ⟨n, hnN, Or.inl ⟨n, rfl, hxn⟩⟩
    · refine Or.inr (Or.inr ⟨N, Subset.rfl, fun n hnN ↦ ?_⟩)
      rw [x.digits_eq_zero_iff]
      exact fun h1 ↦ hex ⟨n, hnN, h1⟩

/-- Bundled Cauchy filter $f(x)$ on `NatCofinalCover` associated to `x : ExtendedNat`. -/
def ExtendedNat.toNatCauchyFilter (x : ExtendedNat) : CauchyFilter NatCofinalCover :=
  ⟨x.toNatFilter, x.isCauchyFilter_toNatFilter⟩

/-- Underlying filter of `ExtendedNat.toNatCauchyFilter`. -/
@[simp]
theorem ExtendedNat.toFilter_toNatCauchyFilter (x : ExtendedNat) :
    x.toNatCauchyFilter.toFilter = x.toNatFilter := rfl

/-- Retraction identity $s(f(x)) = x$ for `x : ExtendedNat`. -/
@[simp]
theorem natCauchyFilterToExtendedNat_toNatCauchyFilter (x : ExtendedNat) :
    natCauchyFilterToExtendedNat x.toNatCauchyFilter = x := by
  apply ExtendedNat.ext
  funext n
  rcases x.digits_eq_zero_or_one n with h0 | h1
  · rw [h0, natCauchyFilterToExtendedNat_digits_eq_zero_iff]
    change ¬ ({NatCofinalCover.of n} ∈ x.toNatFilter)
    rw [ExtendedNat.mem_toNatFilter_iff]
    rintro (⟨m, hm, hxm⟩ | ⟨N, hN, _⟩)
    · rw [mem_singleton_iff] at hm
      cases NatCofinalCover.of.injective hm
      rw [h0] at hxm
      cases hxm
    · have hmem : NatCofinalCover.of (max N (n + 1)) ∈ ({NatCofinalCover.of n} : Set _) :=
        hN ⟨max N (n + 1), mem_Ici.mpr (le_max_left N (n + 1)), rfl⟩
      have heq := NatCofinalCover.of.injective (mem_singleton_iff.mp hmem)
      omega
  · rw [h1, natCauchyFilterToExtendedNat_digits_eq_one_iff]
    exact Or.inl ⟨n, rfl, h1⟩

/-- Inclusion $f(s(F)) \subseteq F$ for any Cauchy filter `F` on `NatCofinalCover`. -/
theorem toNatCauchyFilter_sets_subset (F : CauchyFilter NatCofinalCover) :
    (natCauchyFilterToExtendedNat F).toNatCauchyFilter.toFilter.sets ⊆ F.toFilter.sets := by
  intro U hU
  change U ∈ (natCauchyFilterToExtendedNat F).toNatFilter at hU
  rw [ExtendedNat.mem_toNatFilter_iff] at hU
  rcases hU with ⟨n, hnU, hsn⟩ | ⟨N, hNU, hs0⟩
  · rw [natCauchyFilterToExtendedNat_digits_eq_one_iff] at hsn
    exact mem_of_superset hsn (singleton_subset_iff.mpr hnU)
  · rcases (NatCofinalCover.isCauchyFilter_iff.mp F.isCauchyFilter).2 N with ⟨n, hnN, hnF⟩ | hNF
    · have h0 := hs0 n hnN
      rw [natCauchyFilterToExtendedNat_digits_eq_zero_iff] at h0
      exact False.elim (h0 hnF)
    · exact mem_of_superset hNF hNU

/-- For every Cauchy filter `F` on `NatCofinalCover`, $f(s(F))$ is equivalent to `F`. -/
theorem toNatCauchyFilter_equiv (F : CauchyFilter NatCofinalCover) :
    (natCauchyFilterToExtendedNat F).toNatCauchyFilter ≈ F :=
  cauchyFilterEquiv_of_sets_subset_left
    (natCauchyFilterToExtendedNat F).toNatCauchyFilter.isCauchyFilter
    (toNatCauchyFilter_sets_subset F)

/-- Monotonicity invariance: if `F` and `G` are Cauchy filters on `NatCofinalCover` with
`F.toFilter.sets ⊆ G.toFilter.sets`, then `natCauchyFilterToExtendedNat F` equals
`natCauchyFilterToExtendedNat G`. -/
theorem natCauchyFilterToExtendedNat_eq_of_sets_subset {F G : CauchyFilter NatCofinalCover}
    (hFG : F.toFilter.sets ⊆ G.toFilter.sets) :
    natCauchyFilterToExtendedNat F = natCauchyFilterToExtendedNat G := by
  apply ExtendedNat.ext
  funext n
  rcases (natCauchyFilterToExtendedNat F).digits_eq_zero_or_one n with h0 | h1
  · rw [h0, eq_comm, natCauchyFilterToExtendedNat_digits_eq_zero_iff]
    rw [natCauchyFilterToExtendedNat_digits_eq_zero_iff] at h0
    intro hnG
    rcases (NatCofinalCover.isCauchyFilter_iff.mp F.isCauchyFilter).2 (n + 1) with
      ⟨k, hk, hkF⟩ | htailF
    · have hkG : {NatCofinalCover.of k} ∈ G.toFilter := hFG hkF
      obtain ⟨z, hzk, hzn⟩ := G.isProperFilter (inter_mem hkG hnG)
      have hkn : k = n := NatCofinalCover.of.injective (hzk.symm.trans hzn)
      exact h0 (hkn ▸ hkF)
    · have htailG : NatCofinalCover.of '' Set.Ici (n + 1) ∈ G.toFilter := hFG htailF
      obtain ⟨z, ⟨m, hm, rfl⟩, hzn⟩ := G.isProperFilter (inter_mem htailG hnG)
      rw [mem_Ici] at hm
      have hmn : m = n := NatCofinalCover.of.injective hzn
      omega
  · rw [h1, eq_comm, natCauchyFilterToExtendedNat_digits_eq_one_iff]
    rw [natCauchyFilterToExtendedNat_digits_eq_one_iff] at h1
    exact hFG h1

/-- Equivalence invariance: `natCauchyFilterToExtendedNat` respects equivalence of Cauchy filters
on `NatCofinalCover`. -/
theorem natCauchyFilterToExtendedNat_congr {F G : CauchyFilter NatCofinalCover} (hFG : F ≈ G) :
    natCauchyFilterToExtendedNat F = natCauchyFilterToExtendedNat G := by
  let H : CauchyFilter NatCofinalCover :=
    ⟨F.toFilter ⊔ G.toFilter,
      (cauchyFilterEquiv_iff_isCauchyFilter_sup F.isCauchyFilter).mp hFG⟩
  have hHF : H.toFilter.sets ⊆ F.toFilter.sets := fun _ h ↦ h.1
  have hHG : H.toFilter.sets ⊆ G.toFilter.sets := fun _ h ↦ h.2
  exact (natCauchyFilterToExtendedNat_eq_of_sets_subset hHF).symm.trans
    (natCauchyFilterToExtendedNat_eq_of_sets_subset hHG)

/-- For every `x : ExtendedNat`, `x.toNatFilter` is already a regular Cauchy filter on
`NatCofinalCover`. -/
theorem ExtendedNat.isRegularCauchyFilter_toNatFilter (x : ExtendedNat) :
    IsRegularCauchyFilter x.toNatFilter := by
  refine ⟨x.isCauchyFilter_toNatFilter, fun U hU ↦ ?_⟩
  rcases hU with ⟨n, hnU, hxn⟩ | ⟨N, hNU, hx0⟩
  · refine ⟨{NatCofinalCover.of n}, Or.inl ⟨n, rfl, hxn⟩, ?_⟩
    rw [coverRatherBelow_iff_pair_compl_mem, NatCofinalCover.isCauchyCover_iff]
    refine ⟨isSetCover_iff.mpr fun y ↦ ?_, n + 1, {NatCofinalCover.of n}ᶜ, Or.inl rfl, ?_⟩
    · by_cases hy : y = NatCofinalCover.of n
      · exact ⟨U, Or.inr rfl, hy ▸ hnU⟩
      · exact ⟨{NatCofinalCover.of n}ᶜ, Or.inl rfl, hy⟩
    · rintro _ ⟨k, hk, rfl⟩ hkeq
      rw [mem_Ici] at hk
      have hkn := NatCofinalCover.of.injective (mem_singleton_iff.mp hkeq)
      omega
  · refine ⟨NatCofinalCover.of '' Set.Ici N, Or.inr ⟨N, Subset.rfl, hx0⟩, ?_⟩
    rw [coverRatherBelow_iff_pair_compl_mem, NatCofinalCover.isCauchyCover_iff]
    refine ⟨isSetCover_iff.mpr fun y ↦ ?_, N, U, Or.inr rfl, hNU⟩
    by_cases hy : y ∈ NatCofinalCover.of '' Set.Ici N
    · exact ⟨U, Or.inr rfl, hNU hy⟩
    · exact ⟨(NatCofinalCover.of '' Set.Ici N)ᶜ, Or.inl rfl, hy⟩

/-- Equivalence between equivalence classes of Cauchy filters on `NatCofinalCover` and
`ExtendedNat`. -/
noncomputable def cauchyFilterQuotientNatEquivExtendedNat :
    Quotient (CauchyFilter.instSetoid NatCofinalCover) ≃ ExtendedNat where
  toFun := Quotient.lift natCauchyFilterToExtendedNat fun _ _ ↦ natCauchyFilterToExtendedNat_congr
  invFun x := Quotient.mk _ x.toNatCauchyFilter
  left_inv := Quotient.ind fun F ↦ Quotient.sound (toNatCauchyFilter_equiv F)
  right_inv := natCauchyFilterToExtendedNat_toNatCauchyFilter

/-- Bijection between regular Cauchy filters on `NatCofinalCover` and extended natural numbers
`ExtendedNat`. -/
noncomputable def regularCauchyFilterNatEquivExtendedNat :
    RegularCauchyFilter NatCofinalCover ≃ ExtendedNat :=
  (CauchyFilter.quotientEquivRegularCauchyFilter NatCofinalCover).symm.trans
    cauchyFilterQuotientNatEquivExtendedNat

/-- Forward evaluation of `regularCauchyFilterNatEquivExtendedNat` on a regular Cauchy filter. -/
@[simp]
theorem regularCauchyFilterNatEquivExtendedNat_apply (R : RegularCauchyFilter NatCofinalCover) :
    regularCauchyFilterNatEquivExtendedNat R = natCauchyFilterToExtendedNat R.toCauchyFilter :=
  rfl

/-- Inverse evaluation of `regularCauchyFilterNatEquivExtendedNat` regularizes
`x.toNatCauchyFilter`. -/
theorem regularCauchyFilterNatEquivExtendedNat_symm_apply (x : ExtendedNat) :
    regularCauchyFilterNatEquivExtendedNat.symm x = x.toNatCauchyFilter.regularize :=
  rfl

/-- Underlying filter of `regularCauchyFilterNatEquivExtendedNat.symm x` equals
`x.toNatFilter`. -/
@[simp]
theorem toFilter_regularCauchyFilterNatEquivExtendedNat_symm (x : ExtendedNat) :
    (regularCauchyFilterNatEquivExtendedNat.symm x).toFilter = x.toNatFilter :=
  x.isRegularCauchyFilter_toNatFilter.regularizeCauchyFilter_eq

/-- Under `regularCauchyFilterNatEquivExtendedNat`, the point neighborhood filter of
`NatCofinalCover.of n` maps to `ExtendedNat.ofNat n`. -/
theorem regularCauchyFilterNatEquivExtendedNat_ofPoint (n : ℕ) :
    regularCauchyFilterNatEquivExtendedNat (RegularCauchyFilter.ofPoint (NatCofinalCover.of n)) =
      ExtendedNat.ofNat n := by
  apply regularCauchyFilterNatEquivExtendedNat.symm.injective
  rw [Equiv.symm_apply_apply]
  apply RegularCauchyFilter.ext
  rw [toFilter_regularCauchyFilterNatEquivExtendedNat_symm, RegularCauchyFilter.toFilter_ofPoint]
  refine IsRegularCauchyFilter.eq_of_cauchyFilterEquiv
    (isRegularCauchyFilter_coverNhdsFilter _)
    (ExtendedNat.ofNat n).isRegularCauchyFilter_toNatFilter ?_
  exact cauchyFilterEquiv_of_sets_subset_left (isCauchyFilter_coverNhdsFilter _)
    fun U hU ↦ Or.inl ⟨n, (mem_coverNhdsFilter_iff.mp hU).mem, by simp⟩

/-- The filter associated to `ExtendedNat.infty` is
`Filter.map NatCofinalCover.of Filter.atTop`. -/
theorem ExtendedNat.toNatFilter_infty :
    ExtendedNat.infty.toNatFilter = Filter.map NatCofinalCover.of Filter.atTop := by
  ext U
  simp only [ExtendedNat.mem_toNatFilter_iff, ExtendedNat.digits_infty, zero_ne_one, and_false,
    exists_false, false_or, implies_true, and_true, Filter.mem_map, Filter.mem_atTop_sets,
    image_subset_iff]
  rfl

/-- A sequence `f : ℕ → X` in a precover space `X` is Cauchy if for every Cauchy cover `C` of `X`
there exist `N : ℕ` and `U ∈ C` such that `f n ∈ U` for all `n ≥ N`. -/
def IsCoverCauchySeq {X : Type u} [PrecoverSpace X] (f : ℕ → X) : Prop :=
  ∀ ⦃C : Set (Set X)⦄, IsCauchyCover C → ∃ N : ℕ, ∃ U ∈ C, ∀ n ≥ N, f n ∈ U

/-- Definitional equality for `IsCoverCauchySeq`. -/
theorem isCoverCauchySeq_def {X : Type u} [PrecoverSpace X] (f : ℕ → X) :
    IsCoverCauchySeq f =
      (∀ ⦃C : Set (Set X)⦄, IsCauchyCover C → ∃ N : ℕ, ∃ U ∈ C, ∀ n ≥ N, f n ∈ U) :=
  rfl

/-- Unfolding characterization of `IsCoverCauchySeq`. -/
theorem isCoverCauchySeq_iff {X : Type u} [PrecoverSpace X] {f : ℕ → X} :
    IsCoverCauchySeq f ↔
      ∀ C : Set (Set X), IsCauchyCover C → ∃ N : ℕ, ∃ U ∈ C, ∀ n ≥ N, f n ∈ U :=
  Iff.rfl

/-- A sequence `f : ℕ → X` in a precover space `X` is Cauchy if and only if it is a cover map out
of `NatCofinalCover`. -/
theorem isCoverCauchySeq_iff_isCoverMap {X : Type u} [PrecoverSpace X] {f : ℕ → X} :
    IsCoverCauchySeq f ↔ IsCoverMap (f ∘ NatCofinalCover.of.symm) := by
  rw [isCoverCauchySeq_iff, isCoverMap_iff]
  refine forall_congr' fun C ↦ imp_congr_right fun hC ↦ ?_
  rw [NatCofinalCover.isCauchyCover_iff]
  have hcov : IsSetCover ((fun V ↦ (f ∘ NatCofinalCover.of.symm) ⁻¹' V) '' C) := by
    rw [isSetCover_iff]
    intro m
    obtain ⟨U, hUC, hfm⟩ := hC.exists_mem (f (NatCofinalCover.of.symm m))
    exact ⟨_, mem_image_of_mem _ hUC, hfm⟩
  simp only [hcov, true_and]
  constructor
  · rintro ⟨N, U, hUC, hNU⟩
    refine ⟨N, _, mem_image_of_mem _ hUC, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    simpa using hNU n hn
  · rintro ⟨N, _, ⟨U, hUC, rfl⟩, hNU⟩
    refine ⟨N, U, hUC, fun n hn ↦ ?_⟩
    have hmem := hNU ⟨n, hn, rfl⟩
    simpa using hmem

/-- On a (pseudo)metric space `X` equipped with `CoverSpace.ofPseudoMetric X`, `IsCoverCauchySeq`
is equivalent to Mathlib's `CauchySeq`. -/
theorem isCoverCauchySeq_ofPseudoMetric_iff_cauchySeq {X : Type u} [PseudoMetricSpace X]
    {f : ℕ → X} :
    @IsCoverCauchySeq X (CoverSpace.ofPseudoMetric X).toPrecoverSpace f ↔ CauchySeq f := by
  let p : PrecoverSpace X := (CoverSpace.ofPseudoMetric X).toPrecoverSpace
  constructor
  · intro hf
    rw [Metric.cauchySeq_iff']
    intro ε hε
    let C : Set (Set X) := Set.range fun x : X ↦ Metric.ball x (ε / 2)
    have hC : @IsCauchyCover X p C :=
      PrecoverClosure.of_mem ⟨ε / 2, half_pos hε, Refines.refl C⟩
    obtain ⟨N, _, ⟨x, rfl⟩, hN⟩ := hf hC
    refine ⟨N, fun n hn ↦ ?_⟩
    have hfn := Metric.mem_ball.mp (hN n hn)
    have hfN := Metric.mem_ball.mp (hN N le_rfl)
    calc dist (f n) (f N) ≤ dist (f n) x + dist x (f N) := dist_triangle (f n) x (f N)
      _ = dist (f n) x + dist (f N) x := by rw [dist_comm x (f N)]
      _ < ε / 2 + ε / 2 := add_lt_add hfn hfN
      _ = ε := add_halves ε
  · intro hf C hC
    have hCauchy : @IsCauchyFilter X p (Filter.map f Filter.atTop) :=
      (isCauchyFilter_ofPseudoMetric_iff_cauchy (X := X)).mpr hf
    obtain ⟨U, hUC, hUF⟩ := @IsCauchyFilter.exists_mem_of_isCauchyCover X p _ hCauchy C hC
    rw [Filter.mem_map, Filter.mem_atTop_sets] at hUF
    obtain ⟨N, hN⟩ := hUF
    exact ⟨N, U, hUC, hN⟩

/-- Wrapper form of `isCoverCauchySeq_ofPseudoMetric_iff_cauchySeq` on `MetricCover X`. -/
@[simp]
theorem MetricCover.isCoverCauchySeq_iff_cauchySeq {X : Type u} [PseudoMetricSpace X]
    {f : ℕ → MetricCover X} :
    IsCoverCauchySeq f ↔ CauchySeq f :=
  @isCoverCauchySeq_ofPseudoMetric_iff_cauchySeq X _ f

/-! ### Directed sets, net convergence, and uniform/metric characterizations -/

/-- A preordered type `I` has an upper bound for every finite subset (including the empty subset)
if and only if `I` is nonempty and upward-directed (`IsDirectedOrder I`). -/
theorem forall_finset_exists_upperBound_iff (I : Type u) [Preorder I] :
    (∀ s : Finset I, ∃ N : I, ∀ i ∈ s, i ≤ N) ↔ Nonempty I ∧ IsDirectedOrder I := by
  classical
  constructor
  · intro h
    obtain ⟨i₀, _⟩ := h ∅
    refine ⟨⟨i₀⟩, ⟨fun a b ↦ ?_⟩⟩
    obtain ⟨N, hN⟩ := h {a, b}
    exact ⟨N, hN a (by simp), hN b (by simp)⟩
  · rintro ⟨⟨i₀⟩, _⟩ s
    induction s using Finset.induction_on with
    | empty => exact ⟨i₀, by simp⟩
    | insert a s _ ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨N, haN, hMN⟩ := exists_ge_ge a M
      refine ⟨N, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact haN
      · exact (hM i his).trans hMN

/-- Cofinal precover space structure on a nonempty directed set `I`: a family `C` of subsets of
`I` is a Cauchy cover if and only if `C` covers `I` and some `U ∈ C` contains a tail
`Set.Ici N`. -/
@[instance_reducible]
def DirectedPrecover.instPrecoverSpace (I : Type u) [Preorder I] [Nonempty I]
    [IsDirectedOrder I] : PrecoverSpace I where
  cauchyCovers := {C : Set (Set I) | IsSetCover C ∧ ∃ U ∈ C, ∃ N : I, Set.Ici N ⊆ U}
  isSetCover_of_mem _ hC := hC.1
  univ_singleton_mem :=
    let ⟨i₀⟩ := ‹Nonempty I›
    ⟨isSetCover_singleton_univ I, Set.univ, rfl, i₀, subset_univ _⟩
  mem_of_refines _ _ hC hCD := by
    obtain ⟨U, hUC, N, hNU⟩ := hC.2
    obtain ⟨V, hVD, hUV⟩ := hCD hUC
    exact ⟨hC.1.of_refines hCD, V, hVD, N, hNU.trans hUV⟩
  inter_mem _ D hC hD := by
    refine ⟨isSetCover_iff.mpr fun i ↦ ?_, ?_⟩
    · obtain ⟨U, hUC, hiU⟩ := mem_sUnion_of_isSetCover hC.1 i
      obtain ⟨V, hVD, hiV⟩ := mem_sUnion_of_isSetCover (hD U hUC).1 i
      exact ⟨U ∩ V, ⟨U, hUC, V, hVD, rfl⟩, hiU, hiV⟩
    · obtain ⟨U, hUC, N₁, hN₁⟩ := hC.2
      obtain ⟨V, hVD, N₂, hN₂⟩ := (hD U hUC).2
      obtain ⟨N, h1, h2⟩ := exists_ge_ge N₁ N₂
      exact ⟨U ∩ V, ⟨U, hUC, V, hVD, rfl⟩, N,
        fun i hi ↦ ⟨hN₁ (h1.trans hi), hN₂ (h2.trans hi)⟩⟩

/-- Under standard Lean axioms, `DirectedPrecover.instPrecoverSpace I` satisfies regularity `(CR)`
for every nonempty directed preorder `I`. -/
theorem DirectedPrecover.isRegular_instPrecoverSpace (I : Type u) [Preorder I] [Nonempty I]
    [IsDirectedOrder I] : (DirectedPrecover.instPrecoverSpace I).IsRegular := by
  let p : PrecoverSpace I := DirectedPrecover.instPrecoverSpace I
  intro C hC
  obtain ⟨hCcov, U0, hU0, N, hNU0⟩ := hC
  have hU0_rb : @CoverRatherBelow I p U0 U0 := by
    rw [@coverRatherBelow_iff_pair_compl_mem I p]
    refine ⟨isSetCover_iff.mpr fun x ↦ ?_, U0, Or.inr rfl, N, hNU0⟩
    by_cases hx : x ∈ U0
    · exact ⟨U0, Or.inr rfl, hx⟩
    · exact ⟨U0ᶜ, Or.inl rfl, hx⟩
  refine ⟨isSetCover_iff.mpr fun x ↦ ?_, U0, ⟨U0, hU0, hU0_rb⟩, N, hNU0⟩
  by_cases hNx : N ≤ x
  · exact ⟨U0, ⟨U0, hU0, hU0_rb⟩, hNU0 hNx⟩
  · obtain ⟨U, hUC, hxU⟩ := mem_sUnion_of_isSetCover hCcov x
    refine ⟨{x}, ⟨U, hUC, ?_⟩, rfl⟩
    rw [@coverRatherBelow_iff_pair_compl_mem I p]
    refine ⟨isSetCover_iff.mpr fun y ↦ ?_, {x}ᶜ, Or.inl rfl, N, fun y hy hyeq ↦ ?_⟩
    · by_cases hy : y = x
      · exact ⟨U, Or.inr rfl, hy ▸ hxU⟩
      · exact ⟨{x}ᶜ, Or.inl rfl, hy⟩
    · rw [mem_singleton_iff] at hyeq
      exact hNx (hyeq ▸ hy)

/-- Reflecting `DirectedPrecover.instPrecoverSpace I` yields the same underlying precover space
under standard Lean axioms. -/
@[simp]
theorem DirectedPrecover.reflect_instPrecoverSpace_eq (I : Type u) [Preorder I] [Nonempty I]
    [IsDirectedOrder I] :
    ((DirectedPrecover.instPrecoverSpace I).reflect).toPrecoverSpace =
      DirectedPrecover.instPrecoverSpace I :=
  PrecoverSpace.reflect_eq_self (DirectedPrecover.isRegular_instPrecoverSpace I)

/-- Type wrapper equipping a nonempty directed set `I` with
`DirectedPrecover.instPrecoverSpace I`. -/
def DirectedPrecover (I : Type u) : Type u := I

/-- Canonical equivalence between `I` and `DirectedPrecover I`. -/
def DirectedPrecover.of {I : Type u} : I ≃ DirectedPrecover I := Equiv.refl I

/-- Preorder instance on `DirectedPrecover I` inherited from `I`. -/
instance (I : Type u) [p : Preorder I] : Preorder (DirectedPrecover I) := p

/-- Nonemptiness of `DirectedPrecover I` inherited from `I`. -/
instance (I : Type u) [h : Nonempty I] : Nonempty (DirectedPrecover I) := h

/-- Directedness of `DirectedPrecover I` inherited from `I`. -/
instance (I : Type u) [Preorder I] [d : IsDirectedOrder I] :
    IsDirectedOrder (DirectedPrecover I) := d

/-- Canonical cofinal `PrecoverSpace` structure on `DirectedPrecover I`. -/
instance (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I] :
    PrecoverSpace (DirectedPrecover I) :=
  DirectedPrecover.instPrecoverSpace I

/-- Characterization of Cauchy covers in `DirectedPrecover I`. -/
@[simp]
theorem DirectedPrecover.isCauchyCover_iff {I : Type u} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] {C : Set (Set (DirectedPrecover I))} :
    IsCauchyCover C ↔
      IsSetCover C ∧ ∃ U ∈ C, ∃ N : I, DirectedPrecover.of '' Set.Ici N ⊆ U := by
  have himg : ∀ N : I,
      (DirectedPrecover.of '' Set.Ici N : Set (DirectedPrecover I)) = Set.Ici N :=
    fun N ↦ Set.ext fun y ↦ ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩
  simp only [himg]
  rfl

/-- Type wrapper equipping a nonempty directed set `I` with the reflected `CoverSpace` structure
`(DirectedPrecover.instPrecoverSpace I).reflect`. -/
def DirectedCover (I : Type u) : Type u := I

/-- Canonical equivalence between `I` and `DirectedCover I`. -/
def DirectedCover.of {I : Type u} : I ≃ DirectedCover I := Equiv.refl I

/-- Preorder instance on `DirectedCover I` inherited from `I`. -/
instance (I : Type u) [p : Preorder I] : Preorder (DirectedCover I) := p

/-- Nonemptiness of `DirectedCover I` inherited from `I`. -/
instance (I : Type u) [h : Nonempty I] : Nonempty (DirectedCover I) := h

/-- Directedness of `DirectedCover I` inherited from `I`. -/
instance (I : Type u) [Preorder I] [d : IsDirectedOrder I] :
    IsDirectedOrder (DirectedCover I) := d

/-- Canonical reflected `CoverSpace` structure on `DirectedCover I`. -/
instance (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I] :
    CoverSpace (DirectedCover I) :=
  (DirectedPrecover.instPrecoverSpace I).reflect

/-- Characterization of Cauchy covers in `DirectedCover I` under standard Lean axioms. -/
@[simp]
theorem DirectedCover.isCauchyCover_iff {I : Type u} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] {C : Set (Set (DirectedCover I))} :
    IsCauchyCover C ↔
      IsSetCover C ∧ ∃ U ∈ C, ∃ N : I, DirectedCover.of '' Set.Ici N ⊆ U := by
  change C ∈ ((DirectedPrecover.instPrecoverSpace I).reflect).toPrecoverSpace.cauchyCovers ↔ _
  rw [DirectedPrecover.reflect_instPrecoverSpace_eq]
  have himg : ∀ N : I, (DirectedCover.of '' Set.Ici N : Set (DirectedCover I)) = Set.Ici N :=
    fun N ↦ Set.ext fun y ↦ ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩
  simp only [himg]
  rfl

/-- The cofinal filter `Filter.atTop` is a Cauchy filter on `DirectedPrecover I`. -/
theorem DirectedPrecover.isCauchyFilter_atTop (I : Type u) [Preorder I] [Nonempty I]
    [IsDirectedOrder I] : IsCauchyFilter (Filter.atTop : Filter (DirectedPrecover I)) := by
  rw [isCauchyFilter_iff]
  refine ⟨isProperFilter_iff_neBot.mpr Filter.atTop_neBot, fun C hC ↦ ?_⟩
  rw [DirectedPrecover.isCauchyCover_iff] at hC
  obtain ⟨_, U, hUC, N, hNU⟩ := hC
  refine ⟨U, hUC, Filter.mem_atTop_sets.mpr ⟨DirectedPrecover.of N, fun n hn ↦ hNU ⟨n, hn, rfl⟩⟩⟩

/-- The cofinal filter `Filter.atTop` is a Cauchy filter on `DirectedCover I`. -/
theorem DirectedCover.isCauchyFilter_atTop (I : Type u) [Preorder I] [Nonempty I]
    [IsDirectedOrder I] : IsCauchyFilter (Filter.atTop : Filter (DirectedCover I)) := by
  rw [isCauchyFilter_iff]
  refine ⟨isProperFilter_iff_neBot.mpr Filter.atTop_neBot, fun C hC ↦ ?_⟩
  have hC' : @IsCauchyCover I (DirectedPrecover.instPrecoverSpace I) C :=
    (DirectedPrecover.instPrecoverSpace I).reflect_toPrecoverSpace_le hC
  obtain ⟨_, U, hUC, N, hNU⟩ := hC'
  exact ⟨U, hUC, Filter.mem_atTop_sets.mpr ⟨N, fun n hn ↦ hNU hn⟩⟩

/-- On `ℕ`, the cover space generated by `natCofinalUniformCoverStructure` coincides with the
reflected directed cover space `(DirectedPrecover.instPrecoverSpace ℕ).reflect`. -/
theorem natCofinalUniformCoverStructure_toCoverSpace_eq_directedReflect :
    natCofinalUniformCoverStructure.toCoverSpace =
      (DirectedPrecover.instPrecoverSpace ℕ).reflect := by
  apply CoverSpace.ext
  change precoverClosure natCofinalUniformCoverStructure.uniformCovers =
    ((DirectedPrecover.instPrecoverSpace ℕ).reflect).toPrecoverSpace.cauchyCovers
  rw [precoverClosure_natCofinalUniformCoverStructure,
    DirectedPrecover.reflect_instPrecoverSpace_eq]
  ext C
  exact and_congr_right fun _ ↦
    ⟨fun ⟨N, U, hU, h⟩ ↦ ⟨U, hU, N, h⟩, fun ⟨U, hU, N, h⟩ ↦ ⟨N, U, hU, h⟩⟩

/-- A directed net `f : I → X` into a cover space `X` converges in the cover-space sense if `f` is
a cover map out of `DirectedCover I`. -/
def ConvergesInCover {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {X : Type v} [CoverSpace X] (f : I → X) : Prop :=
  IsCoverMap (X := DirectedCover I) f

/-- Definitional equality for `ConvergesInCover`. -/
theorem convergesInCover_def {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {X : Type v} [CoverSpace X] (f : I → X) :
    ConvergesInCover f = IsCoverMap (X := DirectedCover I) f :=
  rfl

/-- Explicit Cauchy-cover characterization of net convergence: `f : I → X` converges if and only
if for every Cauchy cover `C` of `X`, there exist `U ∈ C` and `N : I` with
`Set.Ici N ⊆ f ⁻¹' U`. -/
theorem convergesInCover_iff {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {X : Type v} [CoverSpace X] {f : I → X} :
    ConvergesInCover f ↔
      ∀ C : Set (Set X), IsCauchyCover C → ∃ U ∈ C, ∃ N : I, Set.Ici N ⊆ f ⁻¹' U := by
  have hrefl : ConvergesInCover f ↔
      @IsCoverMap I X (DirectedPrecover.instPrecoverSpace I) _ f :=
    @isCoverMap_reflect_iff I X (DirectedPrecover.instPrecoverSpace I) _ f
  rw [hrefl, @isCoverMap_iff I X (DirectedPrecover.instPrecoverSpace I) _ f]
  refine forall_congr' fun C ↦ imp_congr_right fun hC ↦ ?_
  change (IsSetCover ((fun V ↦ f ⁻¹' V) '' C) ∧
    ∃ W ∈ (fun V ↦ f ⁻¹' V) '' C, ∃ N : I, Set.Ici N ⊆ W) ↔ _
  have hcov : IsSetCover ((fun V ↦ f ⁻¹' V) '' C) := by
    rw [isSetCover_iff]
    intro i
    obtain ⟨U, hUC, hfi⟩ := hC.exists_mem (f i)
    exact ⟨f ⁻¹' U, mem_image_of_mem _ hUC, hfi⟩
  simp only [hcov, true_and]
  constructor
  · rintro ⟨_, ⟨U, hUC, rfl⟩, N, hNU⟩
    exact ⟨U, hUC, N, hNU⟩
  · rintro ⟨U, hUC, N, hNU⟩
    exact ⟨f ⁻¹' U, mem_image_of_mem _ hUC, N, hNU⟩

/-- For sequences `f : ℕ → X` into a cover space `X`, `ConvergesInCover f` coincides with
`IsCoverCauchySeq f`. -/
theorem convergesInCover_nat_iff_isCoverCauchySeq {X : Type u} [CoverSpace X] {f : ℕ → X} :
    ConvergesInCover f ↔ IsCoverCauchySeq f := by
  rw [convergesInCover_iff, isCoverCauchySeq_iff]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    ⟨fun ⟨U, hU, N, h⟩ ↦ ⟨N, U, hU, h⟩, fun ⟨N, U, hU, h⟩ ↦ ⟨U, hU, N, h⟩⟩

/-- A point `x : X` in a precover space `X` is a cover limit of a net `f : I → X` indexed by a
preordered set `I` if every cover neighborhood `U` of `x` eventually contains `f` along a tail
`Set.Ici N`. -/
def IsCoverNetLimit {I : Type u} [Preorder I] {X : Type v} [PrecoverSpace X]
    (f : I → X) (x : X) : Prop :=
  ∀ ⦃U : Set X⦄, IsCoverNhds x U → ∃ N : I, Set.Ici N ⊆ f ⁻¹' U

/-- Definitional equality for `IsCoverNetLimit`. -/
theorem isCoverNetLimit_def {I : Type u} [Preorder I] {X : Type v} [PrecoverSpace X]
    (f : I → X) (x : X) :
    IsCoverNetLimit f x = (∀ ⦃U : Set X⦄, IsCoverNhds x U → ∃ N : I, Set.Ici N ⊆ f ⁻¹' U) :=
  rfl

/-- Unfolding characterization of `IsCoverNetLimit`. -/
theorem isCoverNetLimit_iff {I : Type u} [Preorder I] {X : Type v} [PrecoverSpace X]
    {f : I → X} {x : X} :
    IsCoverNetLimit f x ↔ ∀ U : Set X, IsCoverNhds x U → ∃ N : I, Set.Ici N ⊆ f ⁻¹' U :=
  Iff.rfl

/-- In a cover space `X`, `IsCoverNetLimit f x` is equivalent to topological convergence
`Filter.Tendsto f Filter.atTop (𝓝 x)` with respect to `CoverSpace.toTopologicalSpace X`. -/
theorem isCoverNetLimit_iff_tendsto {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {X : Type v} [CoverSpace X] {f : I → X} {x : X} :
    IsCoverNetLimit f x ↔
      Filter.Tendsto f Filter.atTop (@nhds X (CoverSpace.toTopologicalSpace X) x) := by
  rw [isCoverNetLimit_iff, Filter.tendsto_atTop']
  refine forall_congr' fun U ↦ ?_
  rw [isCoverNhds_iff_mem_nhds]
  rfl

/-- Every net in a cover space that has a cover limit converges in the cover-space sense. -/
theorem IsCoverNetLimit.convergesInCover {I : Type u} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] {X : Type v} [CoverSpace X] {f : I → X} {x : X}
    (hx : IsCoverNetLimit f x) : ConvergesInCover f := by
  rw [convergesInCover_iff]
  intro C hC
  obtain ⟨U, hUC, hUx⟩ := hC.exists_isCoverNhds x
  obtain ⟨N, hN⟩ := hx hUx
  exact ⟨U, hUC, N, hN⟩

/-- Uniform-space characterization of net convergence: for a uniform space `X` equipped with
`CoverSpace.ofUniformSpace X`, a net `f : I → X` converges if and only if every uniform cover of
`X` contains a member into which `f` eventually maps a tail `Set.Ici N`. -/
theorem convergesInCover_ofUniformSpace_iff {I : Type u} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] {X : Type v} [UniformSpace X] {f : I → X} :
    @ConvergesInCover I _ _ _ X (CoverSpace.ofUniformSpace X) f ↔
      ∀ C ∈ UniformCoverStructure.ofUniformSpace X, ∃ U ∈ C, ∃ N : I, Set.Ici N ⊆ f ⁻¹' U := by
  let cX : CoverSpace X := CoverSpace.ofUniformSpace X
  rw [@convergesInCover_iff I _ _ _ X cX f]
  constructor
  · intro hf C hCU
    exact hf C (PrecoverClosure.of_mem hCU)
  · intro hf C hC
    have hprop : IsProperFilter (Filter.map f Filter.atTop) :=
      (isProperFilter_iff_neBot.mpr Filter.atTop_neBot).map f
    have hCauchy : @IsCauchyFilter X cX.toPrecoverSpace (Filter.map f Filter.atTop) := by
      refine (@isCauchyFilter_iff_of_cauchyCovers_eq_precoverClosure X cX.toPrecoverSpace
        (UniformCoverStructure.ofUniformSpace X).uniformCovers rfl _ hprop).mpr fun D hD ↦ ?_
      obtain ⟨U, hUD, N, hN⟩ := hf D hD
      exact ⟨U, hUD, Filter.mem_map.mpr (Filter.mem_atTop_sets.mpr ⟨N, hN⟩)⟩
    obtain ⟨U, hUC, hUF⟩ :=
      @IsCauchyFilter.exists_mem_of_isCauchyCover X cX.toPrecoverSpace _ hCauchy C hC
    rw [Filter.mem_map, Filter.mem_atTop_sets] at hUF
    obtain ⟨N, hN⟩ := hUF
    exact ⟨U, hUC, N, hN⟩

/-- Wrapper form of `convergesInCover_ofUniformSpace_iff` on `UniformCover X`. -/
theorem UniformCover.convergesInCover_iff {I : Type u} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] {X : Type v} [UniformSpace X] {f : I → UniformCover X} :
    ConvergesInCover f ↔
      ∀ C ∈ UniformCoverStructure.ofUniformSpace X,
        ∃ U ∈ C, ∃ N : I, Set.Ici N ⊆ (fun i ↦ (UniformCover.of X).symm (f i)) ⁻¹' U :=
  @convergesInCover_ofUniformSpace_iff I _ _ _ X _ f

/-- Metric-space characterization of net convergence: for a (pseudo)metric space `X` equipped with
`CoverSpace.ofPseudoMetric X`, a net `f : I → X` converges if and only if for every `ε > 0` there
exists `N : I` such that `dist (f n) (f N) < ε` for all `n ≥ N`. -/
theorem convergesInCover_ofPseudoMetric_iff {I : Type u} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] {X : Type v} [PseudoMetricSpace X] {f : I → X} :
    @ConvergesInCover I _ _ _ X (CoverSpace.ofPseudoMetric X) f ↔
      ∀ ε > (0 : ℝ), ∃ N : I, ∀ n ≥ N, dist (f n) (f N) < ε := by
  rw [CoverSpace.ofPseudoMetric_eq_ofUniformSpace, convergesInCover_ofUniformSpace_iff,
    ← UniformCoverStructure.ofPseudoMetricSpace_eq_ofUniformSpace]
  constructor
  · intro hf ε hε
    let C : Set (Set X) := Set.range fun x : X ↦ Metric.ball x (ε / 2)
    have hC : C ∈ UniformCoverStructure.ofPseudoMetricSpace X :=
      ⟨ε / 2, half_pos hε, Refines.refl C⟩
    obtain ⟨_, ⟨x, rfl⟩, N, hN⟩ := hf C hC
    refine ⟨N, fun n hn ↦ ?_⟩
    have hfn := Metric.mem_ball.mp (hN hn)
    have hfN := Metric.mem_ball.mp (hN le_rfl)
    calc dist (f n) (f N) ≤ dist (f n) x + dist x (f N) := dist_triangle (f n) x (f N)
      _ = dist (f n) x + dist (f N) x := by rw [dist_comm x (f N)]
      _ < ε / 2 + ε / 2 := add_lt_add hfn hfN
      _ = ε := add_halves ε
  · rintro hf C ⟨ε, hε, href⟩
    obtain ⟨N, hN⟩ := hf ε hε
    obtain ⟨U, hUC, hUsub⟩ := href (mem_range_self (f N))
    exact ⟨U, hUC, N, fun n hn ↦ hUsub (Metric.mem_ball.mpr (hN n hn))⟩

/-- Wrapper form of `convergesInCover_ofPseudoMetric_iff` on `MetricCover X`. -/
@[simp]
theorem MetricCover.convergesInCover_iff {I : Type u} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] {X : Type v} [PseudoMetricSpace X] {f : I → MetricCover X} :
    ConvergesInCover f ↔ ∀ ε > (0 : ℝ), ∃ N : I, ∀ n ≥ N, dist (f n) (f N) < ε :=
  @convergesInCover_ofPseudoMetric_iff I _ _ _ X _ f

/-! ### Directed products $I \times X$ and uniform convergence of function families -/

private def directedProdCond {I : Type u} [Preorder I] {X : Type v} [PrecoverSpace X]
    (C : Set (Set (DirectedPrecover I × X))) : Prop :=
  IsCauchyCover {U' : Set X |
      ∃ N : I, ∃ U ∈ C, (DirectedPrecover.of '' Set.Ici N) ×ˢ U' ⊆ U} ∧
    ∀ n : I, IsCauchyCover {U' : Set X | ∃ U ∈ C, ∀ x ∈ U', (DirectedPrecover.of n, x) ∈ U}

@[instance_reducible]
private def directedProdAltPrecover (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (X : Type v) [PrecoverSpace X] : PrecoverSpace (DirectedPrecover I × X) where
  cauchyCovers := {C | directedProdCond C}
  isSetCover_of_mem C hC := isSetCover_iff.mpr fun ⟨m, x⟩ ↦ by
    obtain ⟨U', ⟨U, hUC, hUx⟩, hxU'⟩ := (hC.2 (DirectedPrecover.of.symm m)).exists_mem x
    exact ⟨U, hUC, by simpa using hUx x hxU'⟩
  univ_singleton_mem := by
    obtain ⟨i₀⟩ := ‹Nonempty I›
    exact ⟨isCauchyCover_of_univ_mem ⟨i₀, Set.univ, rfl, subset_univ _⟩,
      fun _ ↦ isCauchyCover_of_univ_mem ⟨Set.univ, rfl, fun _ _ ↦ trivial⟩⟩
  mem_of_refines C D hC hCD := by
    refine ⟨hC.1.mono ?_, fun n ↦ (hC.2 n).mono ?_⟩
    · rintro U' ⟨N, U, hUC, hsub⟩
      obtain ⟨V, hVD, hUV⟩ := hCD hUC
      exact ⟨N, V, hVD, hsub.trans hUV⟩
    · rintro U' ⟨U, hUC, hUx⟩
      obtain ⟨V, hVD, hUV⟩ := hCD hUC
      exact ⟨V, hVD, fun x hx ↦ hUV (hUx x hx)⟩
  inter_mem C D hC hD := by
    refine ⟨?_, fun n ↦ ?_⟩
    · let C' : Set (Set X) :=
        {U' : Set X | ∃ N : I, ∃ U ∈ C, (DirectedPrecover.of '' Set.Ici N) ×ˢ U' ⊆ U}
      let D' : Set X → Set (Set X) := fun U' ↦
        {V' : Set X | ∃ N : I, ∃ U ∈ C, (DirectedPrecover.of '' Set.Ici N) ×ˢ U' ⊆ U ∧
          ∃ V ∈ D U, (DirectedPrecover.of '' Set.Ici N) ×ˢ V' ⊆ V}
      have hD' : ∀ U' ∈ C', IsCauchyCover (D' U') := by
        rintro U' ⟨N₁, U, hUC, hN₁⟩
        refine (hD U hUC).1.mono ?_
        rintro V' ⟨N₂, V, hVD, hN₂⟩
        obtain ⟨N, h1, h2⟩ := exists_ge_ge N₁ N₂
        have htail₁ : DirectedPrecover.of '' Set.Ici N ⊆ DirectedPrecover.of '' Set.Ici N₁ :=
          image_mono fun _ hi ↦ h1.trans hi
        have htail₂ : DirectedPrecover.of '' Set.Ici N ⊆ DirectedPrecover.of '' Set.Ici N₂ :=
          image_mono fun _ hi ↦ h2.trans hi
        exact ⟨N, U, hUC, (prod_mono_left htail₁).trans hN₁,
          V, hVD, (prod_mono_left htail₂).trans hN₂⟩
      refine (hC.1.inter_dep hD').mono ?_
      rintro W' ⟨U', _, V', ⟨N, U, hUC, hUsub, V, hVD, hVsub⟩, rfl⟩
      refine ⟨N, U ∩ V, ⟨U, hUC, V, hVD, rfl⟩, fun p hp ↦ ?_⟩
      exact ⟨hUsub ⟨hp.1, hp.2.1⟩, hVsub ⟨hp.1, hp.2.2⟩⟩
    · let C' : Set (Set X) := {U' : Set X | ∃ U ∈ C, ∀ x ∈ U', (DirectedPrecover.of n, x) ∈ U}
      let D' : Set X → Set (Set X) := fun U' ↦
        {V' : Set X | ∃ U ∈ C, ∃ V ∈ D U,
          (∀ x ∈ U', (DirectedPrecover.of n, x) ∈ U) ∧
            (∀ x ∈ V', (DirectedPrecover.of n, x) ∈ V)}
      have hD' : ∀ U' ∈ C', IsCauchyCover (D' U') := by
        rintro U' ⟨U, hUC, hU'⟩
        exact ((hD U hUC).2 n).mono fun V' ⟨V, hVD, hV'⟩ ↦ ⟨U, hUC, V, hVD, hU', hV'⟩
      refine ((hC.2 n).inter_dep hD').mono ?_
      rintro W' ⟨U', _, V', ⟨U, hUC, V, hVD, hU', hV'⟩, rfl⟩
      exact ⟨U ∩ V, ⟨U, hUC, V, hVD, rfl⟩, fun x hx ↦ ⟨hU' x hx.1, hV' x hx.2⟩⟩

/-- Explicit characterization of Cauchy covers of a directed product `DirectedPrecover I × X`:
a family `C` is a Cauchy cover if and only if the tail-rectangle slices form a Cauchy cover of `X`
and every fiberslice at `n : I` forms a Cauchy cover of `X`. -/
theorem DirectedPrecover.isCauchyCover_prod_iff {I : Type u} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] {X : Type v} [PrecoverSpace X]
    {C : Set (Set (DirectedPrecover I × X))} :
    IsCauchyCover C ↔
      IsCauchyCover {U' : Set X |
          ∃ N : I, ∃ U ∈ C, (DirectedPrecover.of '' Set.Ici N) ×ˢ U' ⊆ U} ∧
        ∀ n : I, IsCauchyCover {U' : Set X |
          ∃ U ∈ C, ∀ x ∈ U', (DirectedPrecover.of n, x) ∈ U} := by
  change C ∈ PrecoverSpace.cauchyCovers (X := DirectedPrecover I × X) ↔ directedProdCond C
  constructor
  · intro hC
    rw [cauchyCovers_prod_eq_precoverClosure] at hC
    refine precoverClosure_subset_cauchyCovers (directedProdAltPrecover I X) ?_ hC
    rintro E (⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩)
    · rw [DirectedPrecover.isCauchyCover_iff] at hA
      obtain ⟨hAcov, U, hUA, N, hNU⟩ := hA
      refine ⟨isCauchyCover_of_univ_mem ⟨N, Prod.fst ⁻¹' U, mem_image_of_mem _ hUA, ?_⟩,
        fun n ↦ ?_⟩
      · rintro ⟨m, _⟩ ⟨hm, _⟩
        exact hNU hm
      · obtain ⟨Un, hUnA, hnUn⟩ := mem_sUnion_of_isSetCover hAcov (DirectedPrecover.of n)
        exact isCauchyCover_of_univ_mem ⟨Prod.fst ⁻¹' Un, mem_image_of_mem _ hUnA,
          fun _ _ ↦ hnUn⟩
    · obtain ⟨i₀⟩ := ‹Nonempty I›
      refine ⟨hB.mono fun V hVB ↦ ⟨i₀, Prod.snd ⁻¹' V, mem_image_of_mem _ hVB, ?_⟩,
        fun n ↦ hB.mono fun V hVB ↦ ⟨Prod.snd ⁻¹' V, mem_image_of_mem _ hVB, fun _ hx ↦ hx⟩⟩
      rintro ⟨_, x⟩ ⟨_, hx⟩
      exact hx
  · rintro ⟨hchar, hslice⟩
    let C' : Set (Set X) :=
      {U' : Set X | ∃ N : I, ∃ U ∈ C, (DirectedPrecover.of '' Set.Ici N) ×ˢ U' ⊆ U}
    let D : Set (Set (DirectedPrecover I × X)) := (fun U' ↦ Prod.snd ⁻¹' U') '' C'
    have hD : IsCauchyCover D := isCoverMap_snd hchar
    let E : Set (DirectedPrecover I × X) → Set (Set (DirectedPrecover I × X)) := fun V ↦
      {W | ∃ U' : Set X, ∃ N : I, ∃ U ∈ C,
        (DirectedPrecover.of '' Set.Ici N) ×ˢ U' ⊆ U ∧ V = Prod.snd ⁻¹' U' ∧
          (W ⊆ Prod.fst ⁻¹' (DirectedPrecover.of '' Set.Ici N) ∨ ∃ W₁ ∈ C, W ⊆ W₁)}
    have href : Refines {Z | ∃ V ∈ D, ∃ W ∈ E V, Z = V ∩ W} C := by
      rintro _ ⟨V, _, W, ⟨U', N, U, hUC, hNU, rfl, hW⟩, rfl⟩
      rcases hW with hWtail | ⟨W₁, hW₁C, hWW₁⟩
      · exact ⟨U, hUC, fun p hp ↦ hNU ⟨hWtail hp.2, hp.1⟩⟩
      · exact ⟨W₁, hW₁C, inter_subset_right.trans hWW₁⟩
    refine (hD.inter_dep ?_).of_refines href
    rintro V ⟨U', ⟨N, U, hUC, hNU⟩, rfl⟩
    let F' : Set (Set (DirectedPrecover I)) :=
      {S' | S' = DirectedPrecover.of '' Set.Ici N ∨
        ∃ n : I, S' = {DirectedPrecover.of n}}
    have hF' : IsCauchyCover F' := by
      rw [DirectedPrecover.isCauchyCover_iff]
      refine ⟨isSetCover_iff.mpr fun m ↦ ⟨{m}, Or.inr ⟨DirectedPrecover.of.symm m, by simp⟩, rfl⟩,
        DirectedPrecover.of '' Set.Ici N, Or.inl rfl, N, Subset.rfl⟩
    let F : Set (Set (DirectedPrecover I × X)) := (fun S' ↦ Prod.fst ⁻¹' S') '' F'
    have hF : IsCauchyCover F := isCoverMap_fst hF'
    let G : Set (DirectedPrecover I × X) → Set (Set (DirectedPrecover I × X)) := fun S ↦
      {T | S = Prod.fst ⁻¹' (DirectedPrecover.of '' Set.Ici N) ∨
        ∃ n : I, S = Prod.fst ⁻¹' {DirectedPrecover.of n} ∧
          ∃ U₁' : Set X, ∃ U₁ ∈ C, (∀ x ∈ U₁', (DirectedPrecover.of n, x) ∈ U₁) ∧
            T = Prod.snd ⁻¹' U₁'}
    have hFG_sub : {Z | ∃ S ∈ F, ∃ T ∈ G S, Z = S ∩ T} ⊆ E (Prod.snd ⁻¹' U') := by
      rintro _ ⟨S, _, T, hT, rfl⟩
      rcases hT with rfl | ⟨n, rfl, U₁', U₁, hU₁C, hU₁', rfl⟩
      · exact ⟨U', N, U, hUC, hNU, rfl, Or.inl inter_subset_left⟩
      · refine ⟨U', N, U, hUC, hNU, rfl, Or.inr ⟨U₁, hU₁C, ?_⟩⟩
        rintro ⟨m, x⟩ ⟨hm, hx⟩
        rw [mem_preimage, mem_singleton_iff] at hm
        subst hm
        exact hU₁' x hx
    refine (hF.inter_dep ?_).mono hFG_sub
    rintro S ⟨S', rfl | ⟨n, rfl⟩, rfl⟩
    · exact isCauchyCover_of_univ_mem (Or.inl rfl)
    · refine (isCoverMap_snd (hslice n)).mono ?_
      rintro _ ⟨U₁', ⟨U₁, hU₁C, hU₁'⟩, rfl⟩
      exact Or.inr ⟨n, rfl, U₁', U₁, hU₁C, hU₁', rfl⟩

private theorem prod_directedCover_precover_eq (I : Type u) [Preorder I] [Nonempty I]
    [IsDirectedOrder I] (X : Type v) [instX : CoverSpace X] :
    (inferInstance : CoverSpace (DirectedCover I × X)).toPrecoverSpace =
      (inferInstance : PrecoverSpace (DirectedPrecover I × X)) := by
  change PrecoverSpace.induced Prod.fst
      ((DirectedPrecover.instPrecoverSpace I).reflect).toPrecoverSpace ⊔
      PrecoverSpace.induced Prod.snd instX.toPrecoverSpace =
    PrecoverSpace.induced Prod.fst (DirectedPrecover.instPrecoverSpace I) ⊔
      PrecoverSpace.induced Prod.snd instX.toPrecoverSpace
  rw [DirectedPrecover.reflect_instPrecoverSpace_eq]

private theorem isCoverMap_directedCover_prod_iff_precover {I : Type u} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] {X : Type v} {Y : Type w} [CoverSpace X] [instY : PrecoverSpace Y]
    {f : DirectedCover I × X → Y} :
    IsCoverMap f ↔
      IsCoverMap (fun p : DirectedPrecover I × X ↦
        f (DirectedCover.of (DirectedPrecover.of.symm p.1), p.2)) := by
  exact Eq.to_iff (by
    change @IsCoverMap (I × X) Y
        (inferInstance : CoverSpace (DirectedCover I × X)).toPrecoverSpace instY f =
      @IsCoverMap (I × X) Y (inferInstance : PrecoverSpace (DirectedPrecover I × X)) instY f
    rw [prod_directedCover_precover_eq I X])

/-- Characterization of cover maps `f : DirectedCover I × X → Y` between cover spaces: `f` is a
cover map if and only if each slice `f(n, ·)` is a cover map and for every Cauchy cover `D` of
`Y`, the subsets `U` of `X` uniformly sent into a single member of `D` past some index `N` form a
Cauchy cover of `X`. -/
theorem isCoverMap_directedCover_prod_iff {I : Type u} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] {X : Type v} {Y : Type w} [CoverSpace X] [CoverSpace Y]
    {f : DirectedCover I × X → Y} :
    IsCoverMap f ↔
      (∀ n : I, IsCoverMap (fun x : X ↦ f (DirectedCover.of n, x))) ∧
        (∀ D : Set (Set Y), IsCauchyCover D →
          IsCauchyCover {U : Set X |
            ∃ N : I, ∃ V ∈ D, (DirectedCover.of '' Set.Ici N) ×ˢ U ⊆ f ⁻¹' V}) := by
  rw [isCoverMap_directedCover_prod_iff_precover, isCoverMap_iff]
  let f' : DirectedPrecover I × X → Y :=
    fun p ↦ f (DirectedCover.of (DirectedPrecover.of.symm p.1), p.2)
  constructor
  · intro hf
    refine ⟨fun n D hD ↦ ?_, fun D hD ↦ ?_⟩
    · have hprod := (DirectedPrecover.isCauchyCover_prod_iff.mp (hf D hD)).2 n
      refine hprod.of_refines ?_
      rintro U' ⟨_, ⟨V, hVD, rfl⟩, hU'⟩
      exact ⟨(fun x : X ↦ f (DirectedCover.of n, x)) ⁻¹' V, mem_image_of_mem _ hVD,
        fun x hx ↦ by simpa [f'] using hU' x hx⟩
    · have hprod := (DirectedPrecover.isCauchyCover_prod_iff.mp (hf D hD)).1
      refine hprod.mono ?_
      rintro U ⟨N, _, ⟨V, hVD, rfl⟩, hsub⟩
      refine ⟨N, V, hVD, ?_⟩
      rintro ⟨_, x⟩ ⟨⟨n, hn, rfl⟩, hx⟩
      exact hsub ⟨⟨n, hn, rfl⟩, hx⟩
  · rintro ⟨hslice, hunif⟩ D hD
    rw [DirectedPrecover.isCauchyCover_prod_iff]
    refine ⟨(hunif D hD).mono ?_, fun n ↦ (hslice n hD).mono ?_⟩
    · rintro U ⟨N, V, hVD, hsub⟩
      refine ⟨N, f' ⁻¹' V, mem_image_of_mem _ hVD, ?_⟩
      rintro ⟨_, x⟩ ⟨⟨n, hn, rfl⟩, hx⟩
      exact hsub ⟨⟨n, hn, rfl⟩, hx⟩
    · rintro _ ⟨V, hVD, rfl⟩
      exact ⟨f' ⁻¹' V, mem_image_of_mem _ hVD, fun _ hx ↦ hx⟩

/-- Uniform-target characterization of cover maps `f : DirectedCover I × X → Y` into a uniform
space `Y` equipped with `CoverSpace.ofUniformSpace Y`: `f` is a cover map if and only if each
slice `f(n, ·)` is a cover map and for every uniform cover `D` of `Y`, the sets `U ⊆ X` admitting
a uniform threshold `N : I` after which each `x ∈ U` stays inside a member of `D` form a Cauchy
cover of `X`. -/
theorem isCoverMap_directedCover_prod_ofUniformSpace_iff {I : Type u} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] {X : Type v} {Y : Type w} [CoverSpace X] [UniformSpace Y]
    {f : DirectedCover I × X → Y} :
    @IsCoverMap (DirectedCover I × X) Y _ (CoverSpace.ofUniformSpace Y).toPrecoverSpace f ↔
      (∀ n : I, @IsCoverMap X Y _ (CoverSpace.ofUniformSpace Y).toPrecoverSpace
          (fun x : X ↦ f (DirectedCover.of n, x))) ∧
        (∀ D ∈ UniformCoverStructure.ofUniformSpace Y,
          IsCauchyCover {U : Set X |
            ∃ N : I, ∀ x ∈ U, ∃ V ∈ D, ∀ n ≥ N, f (DirectedCover.of n, x) ∈ V}) := by
  let cY : CoverSpace Y := CoverSpace.ofUniformSpace Y
  rw [@isCoverMap_directedCover_prod_iff I _ _ _ X Y _ cY f]
  refine and_congr_right fun hslice ↦ ⟨fun hunif D hDU ↦ ?_, fun hunif ↦ ?_⟩
  · refine (hunif D (PrecoverClosure.of_mem hDU)).mono ?_
    rintro U ⟨N, V, hVD, hsub⟩
    exact ⟨N, fun x hx ↦ ⟨V, hVD, fun n hn ↦ hsub ⟨⟨n, hn, rfl⟩, hx⟩⟩⟩
  · let f' : DirectedPrecover I × X → Y :=
      fun p ↦ f (DirectedCover.of (DirectedPrecover.of.symm p.1), p.2)
    have hf' : @IsCoverMap (DirectedPrecover I × X) Y _ cY.toPrecoverSpace f' := by
      refine @isCoverMap_of_subbase (DirectedPrecover I × X) Y _ cY.toPrecoverSpace
        (UniformCoverStructure.ofUniformSpace Y).uniformCovers rfl f' fun E hEU ↦ ?_
      rw [DirectedPrecover.isCauchyCover_prod_iff]
      refine ⟨?_, fun n ↦ (hslice n (PrecoverClosure.of_mem hEU)).mono ?_⟩
      · obtain ⟨E', hE'U, hstar⟩ :=
          (UniformCoverStructure.ofUniformSpace Y).exists_star_refinement hEU
        let C : Set (Set X) :=
          {U : Set X | ∃ N : I, ∀ x ∈ U, ∃ W' ∈ E', ∀ n ≥ N, f (DirectedCover.of n, x) ∈ W'}
        have hC : IsCauchyCover C := hunif E' hE'U
        let Ddep : Set X → Set (Set X) := fun U ↦
          {V : Set X | ∃ N : I, ∃ W ∈ E,
            (DirectedPrecover.of '' Set.Ici N) ×ˢ (U ∩ V) ⊆ f' ⁻¹' W}
        have hDdep : ∀ U ∈ C, IsCauchyCover (Ddep U) := by
          rintro U ⟨N, hUN⟩
          have hE'C : @IsCauchyCover Y cY.toPrecoverSpace E' := PrecoverClosure.of_mem hE'U
          refine (hslice N hE'C).mono ?_
          rintro _ ⟨W', hW'E', rfl⟩
          obtain ⟨W, hWE, hWstar⟩ := hstar W' hW'E'
          refine ⟨N, W, hWE, ?_⟩
          rintro ⟨_, x⟩ ⟨⟨n, hn, rfl⟩, hxU, hxW'⟩
          obtain ⟨W'', hW''E', hxW''⟩ := hUN x hxU
          have hover : SetsOverlap W'' W' := ⟨f (DirectedCover.of N, x), hxW'' N le_rfl, hxW'⟩
          exact hWstar W'' hW''E' hover (hxW'' n hn)
        refine (hC.inter_dep hDdep).mono ?_
        rintro _ ⟨U, _, V, ⟨N, W, hWE, hsub⟩, rfl⟩
        exact ⟨N, f' ⁻¹' W, mem_image_of_mem _ hWE, hsub⟩
      · rintro _ ⟨W, hWE, rfl⟩
        exact ⟨f' ⁻¹' W, mem_image_of_mem _ hWE, fun _ hx ↦ hx⟩
    have hsub : @IsCoverMap (DirectedCover I × X) Y _ cY.toPrecoverSpace f :=
      (@isCoverMap_directedCover_prod_iff_precover I _ _ _ X Y _ cY.toPrecoverSpace f).mpr hf'
    exact (@isCoverMap_directedCover_prod_iff I _ _ _ X Y _ cY f).mp hsub |>.2

/-- Wrapper form of `isCoverMap_directedCover_prod_ofUniformSpace_iff` on `UniformCover Y`. -/
theorem UniformCover.isCoverMap_directedCover_prod_iff {I : Type u} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] {X : Type v} {Y : Type w} [CoverSpace X] [UniformSpace Y]
    {f : DirectedCover I × X → UniformCover Y} :
    IsCoverMap f ↔
      (∀ n : I, IsCoverMap (fun x : X ↦ f (DirectedCover.of n, x))) ∧
        (∀ D ∈ UniformCoverStructure.ofUniformSpace Y,
          IsCauchyCover {U : Set X | ∃ N : I, ∀ x ∈ U, ∃ V ∈ D, ∀ n ≥ N,
            (UniformCover.of Y).symm (f (DirectedCover.of n, x)) ∈ V}) :=
  @isCoverMap_directedCover_prod_ofUniformSpace_iff I _ _ _ X Y _ _ f

/-- Metric-target characterization of cover maps `f : DirectedCover I × X → Y` into a
(pseudo)metric space `Y` equipped with `CoverSpace.ofPseudoMetric Y`: `f` is a cover map if and
only if each slice `f(n, ·)` is a cover map and for every `ε > 0`, the subsets `U ⊆ X` on which
`f(n, x)` is uniformly within `ε` of `f(N, x)` for all `n ≥ N` form a Cauchy cover of `X`. -/
theorem isCoverMap_directedCover_prod_ofPseudoMetric_iff {I : Type u} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] {X : Type v} {Y : Type w} [CoverSpace X] [PseudoMetricSpace Y]
    {f : DirectedCover I × X → Y} :
    @IsCoverMap (DirectedCover I × X) Y _ (CoverSpace.ofPseudoMetric Y).toPrecoverSpace f ↔
      (∀ n : I, @IsCoverMap X Y _ (CoverSpace.ofPseudoMetric Y).toPrecoverSpace
          (fun x : X ↦ f (DirectedCover.of n, x))) ∧
        (∀ ε > (0 : ℝ), IsCauchyCover {U : Set X |
          ∃ N : I, ∀ x ∈ U, ∀ n ≥ N,
            dist (f (DirectedCover.of n, x)) (f (DirectedCover.of N, x)) < ε}) := by
  rw [CoverSpace.ofPseudoMetric_eq_ofUniformSpace,
    isCoverMap_directedCover_prod_ofUniformSpace_iff,
    ← UniformCoverStructure.ofPseudoMetricSpace_eq_ofUniformSpace]
  refine and_congr_right fun _ ↦ ⟨fun hunif ε hε ↦ ?_, fun hmet D ⟨ε, hε, href⟩ ↦ ?_⟩
  · let D : Set (Set Y) := Set.range fun y : Y ↦ Metric.ball y (ε / 2)
    have hD : D ∈ UniformCoverStructure.ofPseudoMetricSpace Y :=
      ⟨ε / 2, half_pos hε, Refines.refl D⟩
    refine (hunif D hD).mono ?_
    rintro U ⟨N, hUN⟩
    refine ⟨N, fun x hx n hn ↦ ?_⟩
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hUN x hx
    have hfn := Metric.mem_ball.mp (hy n hn)
    have hfN := Metric.mem_ball.mp (hy N le_rfl)
    calc dist (f (DirectedCover.of n, x)) (f (DirectedCover.of N, x))
        ≤ dist (f (DirectedCover.of n, x)) y + dist y (f (DirectedCover.of N, x)) :=
          dist_triangle _ y _
      _ = dist (f (DirectedCover.of n, x)) y + dist (f (DirectedCover.of N, x)) y := by
          rw [dist_comm y]
      _ < ε / 2 + ε / 2 := add_lt_add hfn hfN
      _ = ε := add_halves ε
  · refine (hmet ε hε).mono ?_
    rintro U ⟨N, hUN⟩
    refine ⟨N, fun x hx ↦ ?_⟩
    obtain ⟨V, hVD, hVsub⟩ := href (mem_range_self (f (DirectedCover.of N, x)))
    exact ⟨V, hVD, fun n hn ↦ hVsub (Metric.mem_ball.mpr (hUN x hx n hn))⟩

/-- Wrapper form of `isCoverMap_directedCover_prod_ofPseudoMetric_iff` on `MetricCover Y`. -/
theorem MetricCover.isCoverMap_directedCover_prod_iff {I : Type u} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] {X : Type v} {Y : Type w} [CoverSpace X] [PseudoMetricSpace Y]
    {f : DirectedCover I × X → MetricCover Y} :
    IsCoverMap f ↔
      (∀ n : I, IsCoverMap (fun x : X ↦ f (DirectedCover.of n, x))) ∧
        (∀ ε > (0 : ℝ), IsCauchyCover {U : Set X |
          ∃ N : I, ∀ x ∈ U, ∀ n ≥ N,
            dist (f (DirectedCover.of n, x)) (f (DirectedCover.of N, x)) < ε}) :=
  @isCoverMap_directedCover_prod_ofPseudoMetric_iff I _ _ _ X Y _ _ f

/-- Cover-space convergence of a real series $\sum_{n=0}^\infty a_n$, defined as cover-space
convergence of its sequence of partial sums $s_k = \sum_{n=0}^k a_n$. -/
def SeriesConvergesInCover (a : ℕ → ℝ) : Prop :=
  ConvergesInCover (fun k : ℕ ↦ ∑ n ∈ Finset.range (k + 1), a n)

/-- Definitional equality for `SeriesConvergesInCover`. -/
theorem seriesConvergesInCover_def (a : ℕ → ℝ) :
    SeriesConvergesInCover a = ConvergesInCover (fun k : ℕ ↦ ∑ n ∈ Finset.range (k + 1), a n) :=
  rfl

/-- `SeriesConvergesInCover a` holds if and only if the sequence of partial sums
$s_k = \sum_{n=0}^k a_n$ is a cover Cauchy sequence in `ℝ`. -/
theorem seriesConvergesInCover_iff_isCoverCauchySeq {a : ℕ → ℝ} :
    SeriesConvergesInCover a ↔ IsCoverCauchySeq (fun k : ℕ ↦ ∑ n ∈ Finset.range (k + 1), a n) :=
  convergesInCover_nat_iff_isCoverCauchySeq

/-- `SeriesConvergesInCover a` holds if and only if the sequence of partial sums
$s_k = \sum_{n=0}^k a_n$ is a `CauchySeq` in `ℝ`. -/
@[simp]
theorem seriesConvergesInCover_iff_cauchySeq {a : ℕ → ℝ} :
    SeriesConvergesInCover a ↔ CauchySeq (fun k : ℕ ↦ ∑ n ∈ Finset.range (k + 1), a n) :=
  convergesInCover_nat_iff_isCoverCauchySeq.trans isCoverCauchySeq_ofPseudoMetric_iff_cauchySeq

/-- Metric Cauchy characterization of `SeriesConvergesInCover`: for every `ε > 0` there exists
`N : ℕ` such that all partial sums beyond `N` lie within `ε` of the `N`-th partial sum. -/
theorem seriesConvergesInCover_iff_dist {a : ℕ → ℝ} :
    SeriesConvergesInCover a ↔
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ k ≥ N,
        dist (∑ n ∈ Finset.range (k + 1), a n) (∑ n ∈ Finset.range (N + 1), a n) < ε :=
  convergesInCover_ofPseudoMetric_iff

end Papers.arxiv_2412_20835
