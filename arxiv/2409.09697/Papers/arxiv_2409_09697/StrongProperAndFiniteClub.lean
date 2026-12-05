module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Golshani, Rouholah Hoseini Naveh,
   "Adding Abraham clubs and $\alpha$-properness", arXiv:2409.09697 (v1),
   https://arxiv.org/abs/2409.09697v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09697.FiniteAbraham

/-!
# Strong Properness, Non-Collapse of $\aleph_1$, and Finite-Condition Abraham Club Properties

This module formalizes the Section 1 preliminaries and Lemma 1.3 together with the Section 2
generic-filter, ambient-properness, $\omega$-tower non-genericity, and non-triviality results
from Mohammad Golshani and Rouholah Hoseini Naveh, *"Adding Abraham clubs and
$\alpha$-properness"* (`arXiv:2409.09697v1`), under standard Lean axioms:

1. **Section 1 recalls (`IsStronglyGenericCond`, `IsStronglyProper`, `IsAlphaTower`,
   `IsTowerGeneric`, `IsAlphaProper`, `IsLtAlphaProper`)**: Definitions 1.1, 1.2, 1.4, and 1.5 of
   `main.tex`.
2. **Lemma 1.3 (`stronglyProper_isZFProper`, `stronglyProper_isProper`,
   `stronglyProper_preserves_stationary`, `stronglyProper_countable_covering`,
   `stronglyProper_preserves_uncountable`, `stronglyProper_isModelProper_univ`,
   `not_countable_Iio_omega_one`, `stronglyProper_not_collapse_aleph_one`,
   `stronglyProper_bv_not_collapse_aleph_one`)**: every strongly proper forcing notion is proper,
   preserves stationary sets and countable ground coverings, and does not collapse $\aleph_1$.
3. **Section 2 completions (`finiteAbrahamClubDenseFamily`,
   `isDense_and_isLowerSet_of_mem_finiteAbrahamClubDenseFamily`,
   `isClub_genericClubSet_of_isGeneric`, `exists_generic_pfilter_finiteAbrahamClubDenseFamily`,
   `isProper_finiteAbrahamCond`, `not_isZFTowerGeneric_finiteAbraham`,
   `not_exists_le_isZFTowerGeneric_finiteAbraham`, `exists_nontrivial_finiteAbrahamCond`,
   `exists_alphaTower_and_nontrivial_finiteAbrahamCond`)**:
   dense-open family properties, Rasiowa–Sikorski filter existence, ambient `Forcing.IsProper`,
   direct first-order elementarity proof that no condition is $(\mathcal{N}, \mathbb{P})$-generic
   for an $\omega$-tower $\mathcal{N}$ with $\mathbb{P} \in N_0$, and explicit non-trivial
   condition and $\omega$-tower witnesses.

## Source correspondence

* `main.tex`, Section 1 (Definitions 1.1, 1.2, 1.4, 1.5 and
  Lemma 1.3, lines 107–137) and Section 2 (Lemma 2.2, Lemma 2.4, and Lemma 2.7, lines 138–203).

## Formalization notes

* **Ambient tower universe (`main.tex:197`)**: Lemma 2.7 states that $\mathcal{N} =
  \langle N_i : i \le \omega \rangle$ is an $\omega$-tower of elements of $\mathcal{S}$ with
  $\dot{C}, \mathbb{P} \in N_0$. Since `finiteAbrahamPoset ∉ H_ (ℵ_ 1)` (`FiniteAbraham.lean`),
  `not_isZFTowerGeneric_finiteAbraham` takes an `IsAlphaTower` over $H(\lambda)$
  ($\lambda > \aleph_1$). See `Papers/arxiv_2409_09697/README.md`.
-/

public section

universe u v w

open scoped Cardinal Ordinal ZFSet

namespace Papers.arxiv_2409_09697

open FirstOrder FirstOrder.Language

/-! ### 1. Section 1 Recalls (Definitions 1.1, 1.2, 1.4, 1.5) -/

section Section1Recalls

/-- Strong $(N, \mathbb{P})$-genericity (Definition 1.1 of `main.tex`): every dense open subset
$D \subseteq \mathbb{P} \cap N$ is predense below $q$ in $\mathbb{P}$. -/
public abbrev IsStronglyGenericCond (pSet leSet N q : ZFSet.{u}) : Prop :=
  ZFSet.IsZFStrongGeneric pSet leSet N q

/-- Strong properness (Definition 1.2 of `main.tex`): for every large enough regular cardinal
$\lambda$ and club many countable $N \prec (H(\lambda), \in, \lhd^*)$ with $\mathbb{P} \in N$,
every $p \in \mathbb{P} \cap N$ has a strongly $(N, \mathbb{P})$-generic extension. -/
public abbrev IsStronglyProper (pSet leSet : ZFSet.{u}) : Prop :=
  ZFSet.IsZFStrongProper pSet leSet

/-- $\alpha$-tower over $(H(\lambda), \in, \lhd^*)$ (Definition 1.4 of `main.tex`). -/
public abbrev IsAlphaTower (lam : Cardinal.{u}) (wo : ↥(H_ lam) → ↥(H_ lam) → Prop)
    (α : Ordinal.{u}) (N : Ordinal.{u} → ZFSet.{u}) : Prop :=
  ZFSet.IsAlphaTower lam wo α N

/-- $(\mathcal{N}, \mathbb{P})$-genericity along an $\alpha$-tower $\mathcal{N}$
(Definition 1.5 of `main.tex`). -/
public abbrev IsTowerGeneric (pSet leSet : ZFSet.{u}) (α : Ordinal.{u})
    (N : Ordinal.{u} → ZFSet.{u}) (q : ZFSet.{u}) : Prop :=
  ZFSet.IsZFTowerGeneric pSet leSet α N q

/-- $\alpha$-properness of a forcing preorder `(pSet, leSet)` (Definition 1.5 of `main.tex`). -/
public abbrev IsAlphaProper (pSet leSet : ZFSet.{u}) (α : Ordinal.{u}) : Prop :=
  ZFSet.IsZFAlphaProper pSet leSet α

/-- $<\alpha$-properness of a forcing preorder `(pSet, leSet)` (Definition 1.5 of `main.tex`). -/
public abbrev IsLtAlphaProper (pSet leSet : ZFSet.{u}) (α : Ordinal.{u}) : Prop :=
  ZFSet.IsZFLtAlphaProper pSet leSet α

end Section1Recalls

/-! ### 2. Lemma 1.3: Strong Properness Implies Properness and Preserves $\aleph_1$ -/

section Lemma1_3

/-- Every strongly proper set-theoretic forcing preorder is proper (`ZFSet.IsZFProper`). -/
theorem stronglyProper_isZFProper {pSet leSet : ZFSet.{u}}
    (hsp : ZFSet.IsZFStrongProper pSet leSet) : ZFSet.IsZFProper pSet leSet :=
  hsp.isZFProper

/-- Every strongly proper set-theoretic forcing preorder induces a proper ambient preorder
`Forcing.IsProper (ZFSet.ForcingCond pSet leSet)`. -/
theorem stronglyProper_isProper {pSet leSet : ZFSet.{u}} [Fact (ZFSet.IsZFPreorder pSet leSet)]
    (hsp : ZFSet.IsZFStrongProper pSet leSet) :
    Forcing.IsProper (ZFSet.ForcingCond pSet leSet) :=
  hsp.isZFProper.isProper

/-- Every strongly proper forcing preorder preserves stationary subsets of $[X]^{\le\omega}$
against `RegularOpenAlgebra`-clubs. -/
theorem stronglyProper_preserves_stationary {pSet leSet : ZFSet.{u}}
    [Fact (ZFSet.IsZFPreorder pSet leSet)] (hsp : ZFSet.IsZFStrongProper pSet leSet)
    (X : Type v) (𝒮 : Set (Set.CountableSubset X)) (h𝒮 : Set.CountableSubset.IsStationary 𝒮)
    (Φ : (X → Forcing.RegularOpenAlgebra (ZFSet.ForcingCond pSet leSet)) →
      Forcing.RegularOpenAlgebra (ZFSet.ForcingCond pSet leSet))
    (hΦ : Forcing.IsBooleanClub Φ) (p : ZFSet.ForcingCond pSet leSet) :
    ∃ q ≤ p, ∃ a ∈ 𝒮, Forcing.toRegularOpen q ≤
      Φ (Forcing.bvCheckSet (Forcing.RegularOpenAlgebra (ZFSet.ForcingCond pSet leSet))
        (a : Set X)) := by
  let _ : Forcing.IsProper (ZFSet.ForcingCond pSet leSet) := stronglyProper_isProper hsp
  exact Forcing.IsProper.preserves_stationary_univ X 𝒮 h𝒮 Φ hΦ p

/-- Countable ground-model covering for strongly proper forcing preorders. -/
theorem stronglyProper_countable_covering {pSet leSet : ZFSet.{u}}
    [Fact (ZFSet.IsZFPreorder pSet leSet)] (hsp : ZFSet.IsZFStrongProper pSet leSet)
    {K : Type v} [Countable K] {X : Type w}
    (R : K → ZFSet.ForcingCond pSet leSet → X → Prop)
    (hpersist : ∀ k {p q : ZFSet.ForcingCond pSet leSet} {x : X}, q ≤ p → R k p x → R k q x)
    (hdense : ∀ k (p : ZFSet.ForcingCond pSet leSet), ∃ q ≤ p, ∃ x : X, R k q x)
    (p : ZFSet.ForcingCond pSet leSet) :
    ∃ q ≤ p, ∃ A : Set.CountableSubset X, ∀ (k : K) (r : ZFSet.ForcingCond pSet leSet), r ≤ q →
      ∃ s ≤ r, ∃ x ∈ A, R k s x := by
  let _ : Forcing.IsProper (ZFSet.ForcingCond pSet leSet) := stronglyProper_isProper hsp
  exact Forcing.IsProper.exists_countableSubset_covering R hpersist hdense p

/-- No strongly proper forcing preorder forces a surjection from $\omega$ onto an uncountable
ground type `X`. -/
theorem stronglyProper_preserves_uncountable {pSet leSet : ZFSet.{u}}
    (hP : ZFSet.IsZFPreorder pSet leSet) (hsp : ZFSet.IsZFStrongProper pSet leSet)
    {X : Type v} [Uncountable X] (R : ZFSet.{u} → ℕ → X → Prop)
    (hsingle : ∀ ⦃p₁ p₂ : ZFSet.{u}⦄, p₁ ∈ pSet → p₂ ∈ pSet →
      ∀ ⦃n : ℕ⦄ ⦃x₁ x₂ : X⦄, R p₁ n x₁ → R p₂ n x₂ → x₁ ≠ x₂ →
      ¬ ∃ t ∈ pSet, ZFSet.pair t p₁ ∈ leSet ∧ ZFSet.pair t p₂ ∈ leSet)
    (hdense : ∀ (n : ℕ), ∀ p ∈ pSet, ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧ ∃ x : X, R q n x)
    {p : ZFSet.{u}} (hp : p ∈ pSet) :
    ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧ ∃ xStar : X,
      ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet → ∀ (n : ℕ), ¬ R r n xStar :=
  hsp.isZFProper.preserves_uncountable hP R hsingle hdense hp

/-- Every strongly proper forcing poset `(pSet, leSet, one)` is internally proper in `Set.univ`. -/
theorem stronglyProper_isModelProper_univ {pSet leSet one : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hsp : ZFSet.IsZFStrongProper pSet leSet) :
    ZFClass.IsModelProper (Set.univ : ZFClass.{u}) pSet leSet one :=
  hsp.isZFProper.isModelProper_univ hP

/-- The initial segment `Set.Iio (Cardinal.aleph 1).ord` of countable ordinals is not countable. -/
theorem not_countable_Iio_omega_one :
    ¬ (Set.univ : Set (Set.Iio (Cardinal.aleph.{u} 1).ord)).Countable := by
  intro hcnt
  let S : Set ZFSet.{u} := Set.range fun γ : Set.Iio (Cardinal.aleph.{u} 1).ord ↦ γ.1.toZFSet
  have hScnt : S.Countable := by
    have heq : S = (fun γ : Set.Iio (Cardinal.aleph.{u} 1).ord ↦ γ.1.toZFSet) '' Set.univ := by
      ext z; simp [S]
    rw [heq]
    exact hcnt.image fun γ : Set.Iio (Cardinal.aleph.{u} 1).ord ↦ γ.1.toZFSet
  have hSsub : S ⊆ ZFSet.hereditarilyLt (Cardinal.aleph.{u} 1) := by
    rintro _ ⟨γ, rfl⟩
    rw [SetLike.mem_coe, ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_toZFSet,
      Ordinal.card_toZFSet]
    exact Cardinal.lt_ord.mp γ.2
  obtain ⟨M, hM, hsub⟩ := ZFSet.exists_mem_countableElemSubmodels_of_countable hScnt hSsub
  have hδ_lt : ZFSet.ordHeight M < (Cardinal.aleph.{u} 1).ord := ZFSet.ordHeight_lt_omega_one hM
  have hδ_mem : (ZFSet.ordHeight M).toZFSet ∈ M := hsub ⟨⟨ZFSet.ordHeight M, hδ_lt⟩, rfl⟩
  exact (lt_irrefl _) ((ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels hM).mpr hδ_mem)

/-- Non-collapse of $\aleph_1$ under strongly proper forcing: for any functional and total
Boolean-valued relation `b : ℕ → Set.Iio (Cardinal.aleph 1).ord → RegularOpenAlgebra P`, below
every condition `p` there exist `q ≤ p` and a countable ordinal `γStar < ω₁` forced out of the
range of `b`. -/
theorem stronglyProper_not_collapse_aleph_one {pSet leSet : ZFSet.{u}}
    [Fact (ZFSet.IsZFPreorder pSet leSet)] (hsp : ZFSet.IsZFStrongProper pSet leSet)
    (b : ℕ → Set.Iio (Cardinal.aleph 1).ord →
      Forcing.RegularOpenAlgebra (ZFSet.ForcingCond pSet leSet))
    (hfunc : ∀ (n : ℕ) {γ₁ γ₂ : Set.Iio (Cardinal.aleph 1).ord},
      γ₁ ≠ γ₂ → Disjoint (b n γ₁) (b n γ₂))
    (htot : ∀ n : ℕ, (⨆ γ : Set.Iio (Cardinal.aleph 1).ord, b n γ) = ⊤)
    (p : ZFSet.ForcingCond pSet leSet) :
    ∃ q ≤ p, ∃ γStar : Set.Iio (Cardinal.aleph 1).ord,
      Forcing.toRegularOpen q ≤ (⨆ n : ℕ, b n γStar)ᶜ := by
  let _ : Forcing.IsProper (ZFSet.ForcingCond pSet leSet) := stronglyProper_isProper hsp
  let R : ZFSet.ForcingCond pSet leSet → ℕ → Set.Iio (Cardinal.aleph 1).ord → Prop :=
    fun r n γ ↦ Forcing.toRegularOpen r ≤ b n γ
  have hsingle : ∀ ⦃p₁ p₂ : ZFSet.ForcingCond pSet leSet⦄ ⦃n : ℕ⦄
      ⦃γ₁ γ₂ : Set.Iio (Cardinal.aleph 1).ord⦄,
      R p₁ n γ₁ → R p₂ n γ₂ → γ₁ ≠ γ₂ → ¬ Forcing.Compat p₁ p₂ := by
    intro p₁ p₂ n γ₁ γ₂ h1 h2 hne hc
    obtain ⟨r, hr₁, hr₂⟩ := Forcing.compat_iff.mp hc
    have hbot : Forcing.toRegularOpen r ≤ ⊥ := by
      have hle1 : Forcing.toRegularOpen r ≤ b n γ₁ :=
        (Forcing.toRegularOpen.monotone hr₁).trans h1
      have hle2 : Forcing.toRegularOpen r ≤ b n γ₂ :=
        (Forcing.toRegularOpen.monotone hr₂).trans h2
      simpa only [(hfunc n hne).eq_bot] using le_inf hle1 hle2
    exact Forcing.toRegularOpen_ne_bot r (le_bot_iff.mp hbot)
  have hdense : ∀ (n : ℕ) (r : ZFSet.ForcingCond pSet leSet),
      ∃ q ≤ r, ∃ γ : Set.Iio (Cardinal.aleph 1).ord, R q n γ := by
    intro n r
    have hsup_ne :
        (⨆ γ : Set.Iio (Cardinal.aleph 1).ord, Forcing.toRegularOpen r ⊓ b n γ) ≠ ⊥ := by
      rw [← inf_iSup_eq, htot n, inf_top_eq]
      exact Forcing.toRegularOpen_ne_bot r
    have hex : ∃ γ : Set.Iio (Cardinal.aleph 1).ord, Forcing.toRegularOpen r ⊓ b n γ ≠ ⊥ := by
      by_contra! hall
      exact hsup_ne (iSup_eq_bot.mpr hall)
    obtain ⟨γ, hγ_ne⟩ := hex
    obtain ⟨u, hu⟩ := Forcing.exists_toRegularOpen_le hγ_ne
    obtain ⟨q, hqu, hqr⟩ := Forcing.compat_iff.mp
      ((Forcing.toRegularOpen_le_iff.mp (hu.trans inf_le_left)) u le_rfl)
    exact ⟨q, hqr, γ, (Forcing.toRegularOpen.monotone hqu).trans (hu.trans inf_le_right)⟩
  obtain ⟨q, hqp, γStar, hno⟩ := Forcing.IsProper.exists_not_rel_of_not_countable_univ
    not_countable_Iio_omega_one R hsingle hdense p
  refine ⟨q, hqp, γStar, ?_⟩
  rw [le_compl_iff_disjoint_right, disjoint_iff, inf_iSup_eq, iSup_eq_bot]
  intro n
  by_contra hne
  obtain ⟨u, hu⟩ := Forcing.exists_toRegularOpen_le hne
  obtain ⟨r, hru, hrq⟩ := Forcing.compat_iff.mp
    ((Forcing.toRegularOpen_le_iff.mp (hu.trans inf_le_left)) u le_rfl)
  exact hno r hrq n ((Forcing.toRegularOpen.monotone hru).trans (hu.trans inf_le_right))

/-- Boolean-valued non-collapse of $\aleph_1$: for any functional and total Boolean-valued
relation `b : ℕ → Set.Iio (Cardinal.aleph 1).ord → RegularOpenAlgebra P` under a strongly proper
forcing preorder, `⨅ γ : Set.Iio (Cardinal.aleph 1).ord, ⨆ n : ℕ, b n γ = ⊥`. -/
theorem stronglyProper_bv_not_collapse_aleph_one {pSet leSet : ZFSet.{u}}
    [Fact (ZFSet.IsZFPreorder pSet leSet)] (hsp : ZFSet.IsZFStrongProper pSet leSet)
    (b : ℕ → Set.Iio (Cardinal.aleph 1).ord →
      Forcing.RegularOpenAlgebra (ZFSet.ForcingCond pSet leSet))
    (hfunc : ∀ (n : ℕ) {γ₁ γ₂ : Set.Iio (Cardinal.aleph 1).ord},
      γ₁ ≠ γ₂ → Disjoint (b n γ₁) (b n γ₂))
    (htot : ∀ n : ℕ, (⨆ γ : Set.Iio (Cardinal.aleph 1).ord, b n γ) = ⊤) :
    (⨅ γ : Set.Iio (Cardinal.aleph 1).ord, ⨆ n : ℕ, b n γ) = ⊥ := by
  by_contra hne
  obtain ⟨p, hp⟩ := Forcing.exists_toRegularOpen_le hne
  obtain ⟨q, hqp, γStar, hq_compl⟩ :=
    stronglyProper_not_collapse_aleph_one hsp b hfunc htot p
  have hq_le : Forcing.toRegularOpen q ≤ ⨆ n : ℕ, b n γStar :=
    ((Forcing.toRegularOpen.monotone hqp).trans hp).trans (iInf_le _ γStar)
  have hbot : Forcing.toRegularOpen q ≤ ⊥ := by
    simpa only [inf_compl_eq_bot] using le_inf hq_le hq_compl
  exact Forcing.toRegularOpen_ne_bot q (le_bot_iff.mp hbot)

end Lemma1_3

/-! ### 3. Section 2 Completions: Club Dense Family, Properness, Tower Non-Genericity, Witness -/

section Section2Completions

/-- The family $\{D_\gamma : \gamma < \omega_1\} \cup \{E_\gamma : \gamma < \omega_1\}$ of dense
open subsets of `ZFSet.ForcingCond finiteAbrahamPoset finiteAbrahamLe` whose generic filters
induce a club in $\omega_1$. -/
def finiteAbrahamClubDenseFamily :
    Set (Set (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u})) :=
  (Set.range fun γ : Set.Iio (Cardinal.aleph 1).ord ↦ aboveDenseSet.{u} γ.1) ∪
    (Set.range fun γ : Set.Iio (Cardinal.aleph 1).ord ↦ closureDenseSet.{u} γ.1)

/-- Definitional unfolding of `finiteAbrahamClubDenseFamily`. -/
theorem finiteAbrahamClubDenseFamily_def :
    finiteAbrahamClubDenseFamily.{u} =
      ((Set.range fun γ : Set.Iio (Cardinal.aleph 1).ord ↦ aboveDenseSet.{u} γ.1) ∪
        (Set.range fun γ : Set.Iio (Cardinal.aleph 1).ord ↦ closureDenseSet.{u} γ.1)) := by
  rfl

/-- Every set in `finiteAbrahamClubDenseFamily` is dense and downward closed. -/
theorem isDense_and_isLowerSet_of_mem_finiteAbrahamClubDenseFamily
    {D : Set (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u})}
    (hD : D ∈ finiteAbrahamClubDenseFamily.{u}) :
    Forcing.IsDense D ∧ IsLowerSet D := by
  rcases hD with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
  · exact ⟨isDense_aboveDenseSet γ.2, isLowerSet_aboveDenseSet γ.1⟩
  · exact ⟨isDense_closureDenseSet γ.2, isLowerSet_closureDenseSet γ.1⟩

/-- If `G` is a `𝒟`-generic filter for a family `𝒟` containing `finiteAbrahamClubDenseFamily`,
then `genericClubSet G` is a club in $\omega_1$. -/
theorem isClub_genericClubSet_of_isGeneric
    {𝒟 : Set (Set (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u}))}
    (hsub : finiteAbrahamClubDenseFamily.{u} ⊆ 𝒟)
    {G : Order.PFilter (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u})}
    (hG : G.IsGeneric 𝒟) : IsClub (genericClubSet G) :=
  isClub_genericClubSet G
    (fun γ hγ ↦ Set.inter_comm _ _ ▸ (Order.PFilter.isGeneric_iff.mp hG) (aboveDenseSet.{u} γ)
      (hsub (Or.inl ⟨⟨γ, hγ⟩, rfl⟩)))
    (fun γ hγ ↦ Set.inter_comm _ _ ▸ (Order.PFilter.isGeneric_iff.mp hG) (closureDenseSet.{u} γ)
      (hsub (Or.inr ⟨⟨γ, hγ⟩, rfl⟩)))

/-- Rasiowa–Sikorski existence of `𝒮`-generic filters for every countable subfamily
`𝒮 ⊆ finiteAbrahamClubDenseFamily`. -/
theorem exists_generic_pfilter_finiteAbrahamClubDenseFamily
    {𝒮 : Set (Set (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u}))}
    (h𝒮_cnt : 𝒮.Countable) (h𝒮_sub : 𝒮 ⊆ finiteAbrahamClubDenseFamily.{u})
    (p : ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u}) :
    ∃ G : Order.PFilter (ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u}),
      p ∈ G ∧ G.IsGeneric 𝒮 :=
  Forcing.exists_generic_pfilter 𝒮 h𝒮_cnt
    (fun _ hD ↦ (isDense_and_isLowerSet_of_mem_finiteAbrahamClubDenseFamily (h𝒮_sub hD)).1) p

/-- The finite-condition Abraham forcing `FiniteAbrahamCond` is proper (`Forcing.IsProper`). -/
theorem isProper_finiteAbrahamCond : Forcing.IsProper FiniteAbrahamCond.{u} :=
  (Forcing.isDenseEmbedding_of_orderIso finiteAbrahamOrderIso).isProper_iff.mpr
    isZFProper_finiteAbraham.isProper

private noncomputable def aboveDenseZFSet (β : Ordinal.{u}) : ZFSet.{u} :=
  finiteAbrahamPoset.{u}.sep fun x ↦
    ∃ c : FiniteAbrahamCond.{u}, c.toZFSet = x ∧ ∃ M ∈ c.models, β < ZFSet.ordHeight M

private lemma mem_aboveDenseZFSet_iff {β : Ordinal.{u}} {z : ZFSet.{u}} :
    z ∈ aboveDenseZFSet.{u} β ↔
      ∃ c : FiniteAbrahamCond.{u}, c.toZFSet = z ∧ ∃ M ∈ c.models, β < ZFSet.ordHeight M := by
  rw [aboveDenseZFSet, ZFSet.mem_sep]
  exact ⟨fun h ↦ h.2, fun ⟨c, hcz, M, hMc, hβM⟩ ↦
    ⟨hcz ▸ mem_finiteAbrahamPoset_iff.mpr ⟨c, rfl⟩, c, hcz, M, hMc, hβM⟩⟩

private lemma isZFDenseOpen_aboveDenseZFSet {β : Ordinal.{u}} (hβ : β < (Cardinal.aleph 1).ord) :
    ZFSet.IsZFDenseOpen finiteAbrahamPoset.{u} finiteAbrahamLe.{u} (aboveDenseZFSet.{u} β) := by
  rw [ZFSet.isZFDenseOpen_iff]
  refine ⟨ZFSet.sep_subset, fun p_zf hp ↦ ?_, fun d hd q hq hqd ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := mem_finiteAbrahamPoset_iff.mp hp
    obtain ⟨p', hp'p, N, hNp', hβN⟩ := exists_le_ordHeight_gt p hβ
    exact ⟨p'.toZFSet, mem_aboveDenseZFSet_iff.mpr ⟨p', rfl, N, hNp', hβN⟩,
      pair_toZFSet_mem_finiteAbrahamLe_iff.mpr hp'p⟩
  · obtain ⟨c, rfl, M, hMc, hβM⟩ := mem_aboveDenseZFSet_iff.mp hd
    obtain ⟨q', rfl⟩ := mem_finiteAbrahamPoset_iff.mp hq
    exact mem_aboveDenseZFSet_iff.mpr
      ⟨q', rfl, M, (pair_toZFSet_mem_finiteAbrahamLe_iff.mp hqd).1 M hMc, hβM⟩

private def fMemS {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  setTheory.memSymb.boundedFormula₂ (Term.var (Sum.inr i)) (Term.var (Sum.inr j))

private def fEqS {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  (Term.var (Sum.inr i)).bdEqual (Term.var (Sum.inr j))

private lemma realize_fMemS_H {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j : Fin n) :
    (fMemS i j).Realize v xs ↔ (xs i).1 ∈ (xs j).1 := by
  simp only [fMemS, BoundedFormula.realize_rel₂]; rfl

private lemma realize_fEqS_H {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j : Fin n) :
    (fEqS i j).Realize v xs ↔ (xs i).1 = (xs j).1 := by
  simp only [fEqS, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr, Subtype.ext_iff]

private def fIsUpairS {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∀' ((fMemS (Fin.last n) k.castSucc) ⇔
    (fEqS (Fin.last n) i.castSucc ⊔ fEqS (Fin.last n) j.castSucc))

private lemma realize_fIsUpairS {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j k : Fin n) :
    (fIsUpairS i j k).Realize v xs ↔ (xs k).1 = {(xs i).1, (xs j).1} := by
  have _ : ZFSet.IsTransitiveClass (H_ κ : Set ZFSet.{u}) :=
    (ZFSet.isTransitive_hereditarilyLt κ).isTransitiveClass
  simp only [fIsUpairS, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_fMemS_H, realize_fEqS_H, Fin.snoc_last, Fin.snoc_castSucc]
  rw [← ZFSet.IsTransitiveClass.forall_mem_iff_eq_or_eq_iff_eq_pair
    (M := (H_ κ : Set ZFSet.{u})) (ZFSet.mem_toSubstructure_iff.mp (xs i).2)
    (ZFSet.mem_toSubstructure_iff.mp (xs j).2) (ZFSet.mem_toSubstructure_iff.mp (xs k).2)]
  exact ⟨fun h w hw ↦ h ⟨w, ZFSet.mem_toSubstructure_iff.mpr hw⟩,
    fun h w ↦ h w.1 (ZFSet.mem_toSubstructure_iff.mp w.2)⟩

private def fIsPairS {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∃' ∃' ((fIsUpairS i.castSucc.castSucc i.castSucc.castSucc (Fin.last n).castSucc) ⊓
    (fIsUpairS i.castSucc.castSucc j.castSucc.castSucc (Fin.last (n + 1))) ⊓
    (fIsUpairS (Fin.last n).castSucc (Fin.last (n + 1)) k.castSucc.castSucc))

private lemma realize_fIsPairS {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j k : Fin n) :
    (fIsPairS i j k).Realize v xs ↔ (xs k).1 = ZFSet.pair (xs i).1 (xs j).1 := by
  simp only [fIsPairS, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fIsUpairS,
    Fin.snoc_castSucc, Fin.snoc_last]
  refine ⟨fun ⟨a, b, ⟨ha, hb⟩, hk⟩ ↦ by rw [hk, ha, hb, ZFSet.pair_eq_singleton]; rfl,
    fun hk ↦ ?_⟩
  have hi : (xs i).1 ∈ H_ κ := ZFSet.mem_toSubstructure_iff.mp (xs i).2
  have hj : (xs j).1 ∈ H_ κ := ZFSet.mem_toSubstructure_iff.mp (xs j).2
  exact ⟨⟨{(xs i).1}, ZFSet.mem_toSubstructure_iff.mpr (ZFSet.singleton_mem_hereditarilyLt hκ hi)⟩,
    ⟨{(xs i).1, (xs j).1},
      ZFSet.mem_toSubstructure_iff.mpr (ZFSet.upair_mem_hereditarilyLt hκ hi hj)⟩,
    ⟨by simp [ZFSet.pair_eq_singleton], rfl⟩, by simp [hk, ZFSet.pair]⟩

private lemma mem_of_pair_mem_of_isTransitiveS {T x y : ZFSet.{u}} (htr : T.IsTransitive)
    (hp : ZFSet.pair x y ∈ T) : x ∈ T ∧ y ∈ T :=
  ⟨htr.mem_trans (ZFSet.mem_singleton.mpr rfl)
    (htr.mem_trans (ZFSet.mem_insert_iff.mpr (.inl rfl)) hp),
   htr.mem_trans (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
    (htr.mem_trans (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))) hp)⟩

private lemma aboveDenseZFSet_mem_of_mem {lam : Cardinal.{u}} (hlam0 : Cardinal.aleph0 ≤ lam)
    {N : ZFSet.{u}} (hN : ZFSet.IsElemSubmodelIn lam N)
    (hpSet : finiteAbrahamPoset.{u} ∈ N) {β : Ordinal.{u}} (hβN : β.toZFSet ∈ N) :
    aboveDenseZFSet.{u} β ∈ N := by
  have htrH := ZFSet.isTransitive_hereditarilyLt lam
  have htr := htrH.isTransitiveClass
  have hyH : aboveDenseZFSet.{u} β ∈ H_ lam :=
    ZFSet.mem_hereditarilyLt_of_subset ZFSet.sep_subset (hN.1 hpSet)
  let φ : Language.setTheory.BoundedFormula Empty (2 + 1) :=
    ∀' (fMemS 3 2 ⇔ (fMemS 3 0 ⊓ ∃' ∃' (fIsPairS 4 5 3 ⊓ ∃' (fMemS 6 4 ⊓ fMemS 1 6))))
  have hiff (z : ↥((H_ lam).toSubstructure)) : z.1 ∈ aboveDenseZFSet.{u} β ↔
      z.1 ∈ finiteAbrahamPoset.{u} ∧
        ∃ mSet rest : ↥((H_ lam).toSubstructure), z.1 = ZFSet.pair mSet.1 rest.1 ∧
          ∃ M : ↥((H_ lam).toSubstructure), M.1 ∈ mSet.1 ∧ β.toZFSet ∈ M.1 := by
    rw [mem_aboveDenseZFSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hcz, M, hMc, hβM⟩
      have hpair : z.1 = ZFSet.pair (listToZFSet c.models)
          (listToZFSet (c.models.map fun Q ↦ ZFSet.pair Q (finsetToZFSet (c.f Q)))) := by
        rw [← hcz, FiniteAbrahamCond.toZFSet_def]
      obtain ⟨hmH, hrH⟩ :=
        mem_of_pair_mem_of_isTransitiveS htrH (hpair ▸ ZFSet.mem_toSubstructure_iff.mp z.2)
      have hMm : M ∈ listToZFSet c.models := mem_listToZFSet_iff.mpr hMc
      have hβM' : β.toZFSet ∈ M :=
        (ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels (c.models_mem M hMc)).mp hβM
      exact ⟨hcz ▸ mem_finiteAbrahamPoset_iff.mpr ⟨c, rfl⟩,
        ⟨listToZFSet c.models, ZFSet.mem_toSubstructure_iff.mpr hmH⟩,
        ⟨listToZFSet (c.models.map fun Q ↦ ZFSet.pair Q (finsetToZFSet (c.f Q))),
          ZFSet.mem_toSubstructure_iff.mpr hrH⟩, hpair,
        ⟨M, ZFSet.mem_toSubstructure_iff.mpr (htr.mem_of_mem hmH hMm)⟩, hMm, hβM'⟩
    · rintro ⟨hzP, mSet, rest, hzeq, M, hMm, hβM⟩
      obtain ⟨c, hcz⟩ := mem_finiteAbrahamPoset_iff.mp hzP
      have hm_eq : mSet.1 = listToZFSet c.models :=
        (ZFSet.pair_injective
          (hzeq.symm.trans (hcz.symm.trans (FiniteAbrahamCond.toZFSet_def c)))).1
      have hMc : M.1 ∈ c.models := mem_listToZFSet_iff.mp (hm_eq ▸ hMm)
      exact ⟨c, hcz, M.1, hMc,
        (ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels (c.models_mem M.1 hMc)).mpr hβM⟩
  refine hN.mem_of_unique_formula φ ![finiteAbrahamPoset.{u}, β.toZFSet]
    (Fin.cases hpSet (Fin.cases hβN fun i ↦ i.elim0)) hyH ?_ fun y' hy' ↦ ?_
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, BoundedFormula.realize_ex, realize_fMemS_H,
      realize_fIsPairS hlam0]
    exact fun z ↦ by simpa [Fin.snoc] using hiff z
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, BoundedFormula.realize_ex, realize_fMemS_H,
      realize_fIsPairS hlam0] at hy'
    refine Subtype.ext (ZFSet.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩)
    · have hwH : w ∈ H_ lam := htr.mem_of_mem (ZFSet.mem_toSubstructure_iff.mp y'.2) hw
      exact (hiff ⟨w, ZFSet.mem_toSubstructure_iff.mpr hwH⟩).mpr
        (by simpa [Fin.snoc] using (hy' ⟨w, ZFSet.mem_toSubstructure_iff.mpr hwH⟩).1 hw)
    · have hwH : w ∈ H_ lam := htr.mem_of_mem hyH hw
      exact (hy' ⟨w, ZFSet.mem_toSubstructure_iff.mpr hwH⟩).2
        (by simpa [Fin.snoc] using (hiff ⟨w, ZFSet.mem_toSubstructure_iff.mpr hwH⟩).mp hw)

private lemma exists_index_ordHeight_straddleS (p : FiniteAbrahamCond.{u}) {γ : Ordinal.{u}}
    (h_lt : ∃ M ∈ p.models, ZFSet.ordHeight M < γ)
    (h_ge : ∃ N ∈ p.models, γ ≤ ZFSet.ordHeight N) :
    ∃ (i : ℕ) (hi : i + 1 < p.models.length),
      ZFSet.ordHeight (p.models[i]'(Nat.lt_of_succ_lt hi)) < γ ∧
      γ ≤ ZFSet.ordHeight (p.models[i + 1]'hi) := by
  obtain ⟨M, hM, hMlt⟩ := h_lt
  obtain ⟨j₀, hj₀, rfl⟩ := List.mem_iff_getElem.mp hM
  have h0_pos : 0 < p.models.length := Nat.zero_lt_of_lt hj₀
  have h0_lt : ZFSet.ordHeight (p.models[0]'h0_pos) < γ := by
    rcases Nat.eq_zero_or_pos j₀ with rfl | hpos
    · exact hMlt
    · exact (p.ordHeight_lt_of_lt hpos hj₀).trans hMlt
  obtain ⟨N, hN, hNge⟩ := h_ge
  obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hN
  have h_ind : ∀ m (hm : m < p.models.length), γ ≤ ZFSet.ordHeight (p.models[m]'hm) →
      ∃ (i : ℕ) (hi : i + 1 < p.models.length),
        ZFSet.ordHeight (p.models[i]'(Nat.lt_of_succ_lt hi)) < γ ∧
        γ ≤ ZFSet.ordHeight (p.models[i + 1]'hi) := fun m ↦ by
    induction m with
    | zero => exact fun _ hm_ge ↦ False.elim ((not_le_of_gt h0_lt) hm_ge)
    | succ m ih =>
      intro hm1 hm1_ge
      have hm : m < p.models.length := Nat.lt_of_succ_lt hm1
      by_cases hm_ge : γ ≤ ZFSet.ordHeight (p.models[m]'hm)
      · exact ih hm hm_ge
      · exact ⟨m, hm1, lt_of_not_ge hm_ge, hm1_ge⟩
  exact h_ind k hk (hk_eq ▸ hNge)

private lemma exists_le_witness_of_forces_mem_clubName (p : FiniteAbrahamCond.{u})
    {γ : Ordinal.{u}} (hγ : γ < (Cardinal.aleph 1).ord)
    (hq : Forcing.toRegularOpen p.toForcingCond ≤
      Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.toZFSet) finiteAbrahamClubName.{u}) :
    ∃ r : FiniteAbrahamCond.{u}, r ≤ p ∧ ∃ M ∈ r.models, ZFSet.ordHeight M = γ := by
  rw [finiteAbrahamClubName_def,
    ZFSet.toRegularOpen_le_bvMem_bvOrdSetName_iff finiteAbrahamClubWitness p.toForcingCond hγ,
    Forcing.isPredenseBelow_iff] at hq
  obtain ⟨s, hsW, hps⟩ := hq p.toForcingCond le_rfl
  obtain ⟨w, hwp, hws⟩ := Forcing.compat_iff.mp hps
  let r := finiteAbrahamOrderIso.symm w
  have hr_eq : r.toForcingCond = w := by
    rw [← finiteAbrahamOrderIso_apply, finiteAbrahamOrderIso.apply_symm_apply]
  have hrp : r ≤ p := by
    rw [← finiteAbrahamOrderIso_symm_toForcingCond p]
    exact finiteAbrahamOrderIso.symm.map_rel_iff.mpr hwp
  exact ⟨r, hrp, toForcingCond_mem_finiteAbrahamClubWitness_iff.mp
    (isLowerSet_finiteAbrahamClubWitness ⟨γ, hγ⟩ (hr_eq.symm ▸ hws) hsW)⟩

/-- Refutation of $\omega$-tower genericity for finite-condition Abraham forcing: for any
cardinal $\lambda$, binary relation $\lhd^*$ on $H(\lambda)$, and $\omega$-tower
$\mathcal{N} = \langle N_i : i \le \omega \rangle$ over $(H(\lambda), \in, \lhd^*)$ with
$\mathbb{P} \in N_0$, no condition $q \in \mathbb{P}$ is $(\mathcal{N}, \mathbb{P})$-generic. -/
theorem not_isZFTowerGeneric_finiteAbraham {lam : Cardinal.{u}}
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {N : Ordinal.{u} → ZFSet.{u}}
    (hN : ZFSet.IsAlphaTower lam wo Ordinal.omega0 N) (hpSet : finiteAbrahamPoset.{u} ∈ N 0)
    (qZF : ZFSet.{u}) :
    ¬ ZFSet.IsZFTowerGeneric finiteAbrahamPoset.{u} finiteAbrahamLe.{u} Ordinal.omega0 N qZF := by
  intro hg
  obtain ⟨q, rfl⟩ := mem_finiteAbrahamPoset_iff.mp hg.1
  have hlam1 : Cardinal.aleph 1 ≤ lam := by
    have hnot := finiteAbrahamPoset_notMem_hereditarilyLt_aleph_one.{u}
    rw [ZFSet.mem_hereditarilyLt_iff, not_lt] at hnot
    exact (hnot.trans_lt
      (ZFSet.mem_hereditarilyLt_iff.mp ((hN.isElemSubmodelIn zero_le).1 hpSet))).le
  have hlam0 : Cardinal.aleph0 ≤ lam := Cardinal.aleph0_lt_aleph_one.le.trans hlam1
  have hq_forces : ∀ k : ℕ,
      Forcing.toRegularOpen q.toForcingCond ≤
        Forcing.BVSet.bvMem
          (Forcing.BVSet.checkZF (ZFSet.ordHeight (N (k : Ordinal.{u}))).toZFSet)
          finiteAbrahamClubName.{u} := fun k ↦ by
    have hk_le : (k : Ordinal.{u}) ≤ Ordinal.omega0 := (Ordinal.natCast_lt_omega0 k).le
    have hNk_elem := hN.isElemSubmodelIn hk_le
    have hNk'_S := hN.inter_mem_countableElemSubmodels hlam1 hk_le
    let δk := ZFSet.ordHeight (N (k : Ordinal.{u}))
    have hδk_eq : ZFSet.ordHeight (N (k : Ordinal.{u}) ∩ H_ (Cardinal.aleph 1)) = δk :=
      ZFSet.ordHeight_inter_hereditarilyLt_aleph_one _
    have hδk_lt : δk < (Cardinal.aleph 1).ord := hδk_eq ▸ ZFSet.ordHeight_lt_omega_one hNk'_S
    have hδk_pos : (0 : Ordinal.{u}) < δk := Ordinal.omega0_pos.trans_le
      (hδk_eq ▸ ZFSet.omega0_le_ordHeight_of_mem_countableElemSubmodels hNk'_S)
    refine forces_mem_clubName_of_forces_limitPoint q.toForcingCond hδk_lt ?_
    have hstep : ∀ β : Set.Iio δk,
        Forcing.toRegularOpen q.toForcingCond ≤
          ⨆ α : {α : Set.Iio δk // β.1 < α.1},
            Forcing.BVSet.bvMem (Forcing.BVSet.checkZF α.1.1.toZFSet)
              finiteAbrahamClubName.{u} := fun β ↦ by
      have hβ_lt_ω1 := β.2.trans hδk_lt
      have hDβ_in_Nk := aboveDenseZFSet_mem_of_mem hlam0 hNk_elem
        (hN.subset_of_le hlam1 bot_le hk_le hpSet)
        ((ZFSet.lt_ordHeight_iff_of_isElemSubmodelIn hlam1 hNk_elem (hN.countable _ hk_le)).mp
          β.2).2
      have hpred : Forcing.IsPredenseBelow q.toForcingCond
          {s : ZFSet.ForcingCond finiteAbrahamPoset.{u} finiteAbrahamLe.{u} |
            s.val ∈ aboveDenseZFSet.{u} β.1 ∩ N (k : Ordinal.{u})} := by
        rw [← q.toForcingCond_val] at hg
        exact (ZFSet.isZFPredenseBelow_iff_forcingCond (q := q.toForcingCond)).mp
          ((hg.isZFGenericCond hk_le).2 _ hDβ_in_Nk (isZFDenseOpen_aboveDenseZFSet hβ_lt_ω1))
      rw [Forcing.isPredenseBelow_iff_toRegularOpen_le_biSup] at hpred
      refine hpred.trans (iSup₂_le fun s hs ↦ ?_)
      obtain ⟨hsD, hsNk⟩ := ZFSet.mem_inter.mp hs
      obtain ⟨c, hcs, M, hMc, hβM⟩ := mem_aboveDenseZFSet_iff.mp hsD
      have hc_in_Nk' : c.toZFSet ∈ N (k : Ordinal.{u}) ∩ H_ (Cardinal.aleph 1) :=
        ZFSet.mem_inter.mpr ⟨hcs.symm ▸ hsNk, c.toZFSet_mem_hereditarilyLt_aleph_one⟩
      have hM_in_Nk' := (c.mem_of_toZFSet_mem_of_isTransitive
        (ZFSet.isTransitive_of_mem_countableElemSubmodels hNk'_S) hc_in_Nk').1 M hMc
      have hM_lt_δk : ZFSet.ordHeight M < δk :=
        hδk_eq ▸ ZFSet.ordHeight_lt_of_mem_countableElemSubmodels (c.models_mem M hMc)
          hNk'_S hM_in_Nk'
      have hs_eq : s = c.toForcingCond :=
        ZFSet.ForcingCond.ext_val (hcs.symm.trans c.toForcingCond_val.symm)
      rw [hs_eq]
      have hM_le : Forcing.toRegularOpen c.toForcingCond ≤
          Forcing.BVSet.bvMem (Forcing.BVSet.checkZF (ZFSet.ordHeight M).toZFSet)
            finiteAbrahamClubName.{u} := by
        rw [finiteAbrahamClubName_def,
          ZFSet.toRegularOpen_le_bvMem_bvOrdSetName_iff finiteAbrahamClubWitness c.toForcingCond
            (ZFSet.ordHeight_lt_omega_one (c.models_mem M hMc)),
          Forcing.isPredenseBelow_iff]
        exact fun r hr ↦ ⟨c.toForcingCond,
          toForcingCond_mem_finiteAbrahamClubWitness_iff.mpr ⟨M, hMc, rfl⟩,
          Forcing.compat_iff.mpr ⟨r, le_rfl, hr⟩⟩
      exact hM_le.trans
        (le_iSup (fun α : {α : Set.Iio δk // β.1 < α.1} ↦
          Forcing.BVSet.bvMem (Forcing.BVSet.checkZF α.1.1.toZFSet)
            finiteAbrahamClubName.{u}) ⟨⟨ZFSet.ordHeight M, hM_lt_δk⟩, hβM⟩)
    rw [bvIsLimitPointOfClub_def]
    refine le_inf ?_ (le_iInf hstep)
    exact (hstep ⟨0, hδk_pos⟩).trans (iSup_le fun α ↦
      le_iSup (fun γ : Set.Iio δk ↦
        Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.1.toZFSet) finiteAbrahamClubName.{u}) α.1)
  have hδ0_lt := ZFSet.ordHeight_lt_omega_one_of_card_le (hN.countable 0 bot_le)
  have hδω_lt := ZFSet.ordHeight_lt_omega_one_of_card_le (hN.countable Ordinal.omega0 le_rfl)
  obtain ⟨q₀, hq₀q, M₀, hM₀, hM₀_eq⟩ :=
    exists_le_witness_of_forces_mem_clubName q hδ0_lt (by simpa using hq_forces 0)
  have hM₀_lt_δω : ZFSet.ordHeight M₀ < ZFSet.ordHeight (N Ordinal.omega0) := by
    rw [hM₀_eq]; simpa using hN.ordHeight_strictMono hlam1 Ordinal.omega0_pos le_rfl
  obtain ⟨q', hq'q₀, M₁, hM₁, hδω_lt_M₁⟩ := exists_le_ordHeight_gt q₀ hδω_lt
  obtain ⟨i, hi, hi_lt_δω, hδω_le_i1⟩ := exists_index_ordHeight_straddleS q'
    ⟨M₀, hq'q₀.1 M₀ hM₀, hM₀_lt_δω⟩ ⟨M₁, hM₁, hδω_lt_M₁.le⟩
  rw [hN.ordHeight_limit le_rfl Ordinal.isSuccLimit_omega0] at hi_lt_δω
  have : Nonempty (Set.Iio Ordinal.omega0) := ⟨⟨0, Ordinal.omega0_pos⟩⟩
  obtain ⟨ζ, hi_lt_ζ⟩ := (lt_ciSup_iff Ordinal.bddAbove_of_small).mp hi_lt_δω
  obtain ⟨n, hn_eq⟩ := Ordinal.lt_omega0.mp ζ.2
  let m : ℕ := n + 1
  have hnm := hN.ordHeight_strictMono hlam1
    (Nat.cast_lt.mpr (Nat.lt_succ_self n)) (Ordinal.natCast_lt_omega0 m).le
  have hm_m1 := hN.ordHeight_strictMono hlam1
    (Nat.cast_lt.mpr (Nat.lt_succ_self m)) (Ordinal.natCast_lt_omega0 (m + 1)).le
  have hm1_δω := hN.ordHeight_strictMono hlam1 (Ordinal.natCast_lt_omega0 (m + 1)) le_rfl
  let ξ : Ordinal.{u} := ZFSet.ordHeight (N (m : Ordinal.{u})) + 1
  have hξ_lt_i1 : ξ < ZFSet.ordHeight (q'.models[i + 1]'hi) :=
    ((Order.add_one_le_of_lt hm_m1).trans_lt hm1_δω).trans_le hδω_le_i1
  have hξ_mem := (ZFSet.lt_ordHeight_iff_of_mem_countableElemSubmodels
    (q'.models_mem _ (List.getElem_mem hi))).mp hξ_lt_i1
  let q'' := q'.insertConstraint i hi ξ.toZFSet hξ_mem
  have hq''q : q'' ≤ q := (q'.insertConstraint_le i hi ξ.toZFSet hξ_mem).trans (hq'q₀.trans hq₀q)
  have hδm_lt := ZFSet.ordHeight_lt_omega_one_of_card_le
    (hN.countable (m : Ordinal.{u}) (Ordinal.natCast_lt_omega0 m).le)
  obtain ⟨r, hrq'', Q, hQr, hQ_eq⟩ := exists_le_witness_of_forces_mem_clubName q'' hδm_lt
    (by simpa using (Forcing.toRegularOpen.monotone
      (toForcingCond_le_iff.mpr hq''q)).trans (hq_forces m))
  rcases ordHeight_le_or_lt_of_le_insertConstraint q' i hi hξ_lt_i1 hrq'' hQr with hle | hgt
  · exact (not_le_of_gt ((hn_eq ▸ hi_lt_ζ).trans hnm)) (hQ_eq ▸ hle)
  · exact (not_lt_of_ge (Order.lt_add_one_iff.mpr le_rfl).le) (hQ_eq ▸ hgt)

/-- No condition $p \in \mathbb{P} \cap N_0$ has an $(\mathcal{N}, \mathbb{P})$-generic extension
$q \le p$ along an $\omega$-tower $\mathcal{N}$ over $(H(\lambda), \in, \lhd^*)$ with
$\mathbb{P} \in N_0$. -/
theorem not_exists_le_isZFTowerGeneric_finiteAbraham {lam : Cardinal.{u}}
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {N : Ordinal.{u} → ZFSet.{u}}
    (hN : ZFSet.IsAlphaTower lam wo Ordinal.omega0 N) (hpSet : finiteAbrahamPoset.{u} ∈ N 0)
    {pZF : ZFSet.{u}} (_hpP : pZF ∈ finiteAbrahamPoset.{u}) (_hpN : pZF ∈ N 0) :
    ¬ ∃ qZF : ZFSet.{u}, ZFSet.pair qZF pZF ∈ finiteAbrahamLe.{u} ∧
      ZFSet.IsZFTowerGeneric finiteAbrahamPoset.{u} finiteAbrahamLe.{u} Ordinal.omega0 N qZF :=
  fun ⟨qZF, _, hq⟩ ↦ not_isZFTowerGeneric_finiteAbraham hN hpSet qZF hq

/-- Unconditional non-triviality witness for `FiniteAbrahamCond`: there exists a condition `p`
with two nested countable elementary submodels `[M₀, M₁]` and a non-empty side constraint
`p.f M₀`. -/
theorem exists_nontrivial_finiteAbrahamCond :
    ∃ p : FiniteAbrahamCond.{u}, p.models.length = 2 ∧ ∃ M ∈ p.models, (p.f M).Nonempty := by
  classical
  obtain ⟨M₀, hM₀, _⟩ := ZFSet.exists_mem_countableElemSubmodels_of_countable
    (Set.countable_empty : (∅ : Set ZFSet.{u}).Countable) (Set.empty_subset _)
  obtain ⟨M₁, hM₁, hsub₁⟩ := ZFSet.exists_mem_countableElemSubmodels_of_countable
    (Set.countable_singleton M₀)
    (Set.singleton_subset_iff.mpr
      (ZFSet.mem_hereditarilyLt_aleph_one_of_mem_countableElemSubmodels hM₀))
  have hM₀M₁ : M₀ ∈ M₁ := hsub₁ (Set.mem_singleton M₀)
  let p : FiniteAbrahamCond.{u} :=
    { models := [M₀, M₁]
      f := fun M ↦ if M = M₀ then {M₀} else ∅
      models_mem := fun M hM ↦ by
        rcases List.mem_cons.mp hM with rfl | hM'
        · exact hM₀
        · exact (List.mem_singleton.mp hM') ▸ hM₁
      models_chain := List.pairwise_pair.mpr hM₀M₁
      f_default := fun M hM ↦ by
        have hne₀ : M ≠ M₀ := fun h ↦ hM (h ▸ List.mem_cons_self)
        simp [hne₀]
      f_subset_hereditarily := fun M _ x hx ↦ by
        split_ifs at hx with h
        · rw [Finset.mem_singleton.mp hx]
          exact ZFSet.mem_hereditarilyLt_aleph_one_of_mem_countableElemSubmodels hM₀
        · exact False.elim (Finset.notMem_empty x hx)
      f_step := fun i hi x hx ↦ by
        have hi0 : i = 0 := by dsimp at hi; omega
        subst hi0
        simp only [List.getElem_cons_zero, ↓reduceIte, Finset.mem_singleton] at hx
        subst hx
        simpa using hM₀M₁ }
  refine ⟨p, rfl, M₀, List.mem_cons_self, ⟨M₀, ?_⟩⟩
  simp [p]

/-- Unconditional joint-hypothesis witness for `not_isZFTowerGeneric_finiteAbraham` and
`not_exists_le_isZFTowerGeneric_finiteAbraham`: there exist a large enough regular cardinal
$\lambda$, a well-order on $H(\lambda)$, an $\omega$-tower $\mathcal{N}$ over $H(\lambda)$
with $\mathbb{P}, \le_{\mathbb{P}} \in N_0$, and a non-trivial condition $p \in \mathbb{P} \cap
N_0$.
-/
theorem exists_alphaTower_and_nontrivial_finiteAbrahamCond :
    ∃ (lam : Cardinal.{u}) (wo : ↥(H_ lam) → ↥(H_ lam) → Prop) (N : Ordinal.{u} → ZFSet.{u})
      (p : FiniteAbrahamCond.{u}),
      IsWellOrder ↥(H_ lam) wo ∧ ZFSet.IsLargeEnoughRegCard finiteAbrahamPoset.{u} lam ∧
      ZFSet.IsAlphaTower lam wo Ordinal.omega0 N ∧ finiteAbrahamPoset.{u} ∈ N 0 ∧
      finiteAbrahamLe.{u} ∈ N 0 ∧ p.toZFSet ∈ finiteAbrahamPoset.{u} ∧ p.toZFSet ∈ N 0 ∧
      p.models.length = 2 ∧ ∃ M ∈ p.models, (p.f M).Nonempty := by
  obtain ⟨p, hp_len, hp_f⟩ := exists_nontrivial_finiteAbrahamCond.{u}
  obtain ⟨lam, hlam1, hlam⟩ :=
    ZFSet.exists_isLargeEnoughRegCard_ge finiteAbrahamPoset.{u} (Cardinal.aleph 1)
  let wo : ↥(H_ lam) → ↥(H_ lam) → Prop := WellOrderingRel
  have hω_lt_ω1 : Ordinal.omega0 < (Cardinal.aleph.{u} 1).ord :=
    Cardinal.lt_ord.mpr (Ordinal.card_omega0 ▸ Cardinal.aleph0_lt_aleph_one)
  let S : Set ZFSet.{u} := {finiteAbrahamPoset.{u}, finiteAbrahamLe.{u}, p.toZFSet}
  obtain ⟨N, hN, hSN0⟩ := ZFSet.exists_isAlphaTower hlam.1 hlam1 wo hω_lt_ω1 (Set.to_countable S)
    (by
      rintro z (rfl | rfl | rfl)
      · exact hlam.mem_hereditarilyLt
      · exact hlam.prod_mem_hereditarilyLt isZFPreorder_finiteAbraham.1
      · exact ZFSet.hereditarilyLt_mono hlam1 p.toZFSet_mem_hereditarilyLt_aleph_one)
  exact ⟨lam, wo, N, p, inferInstance, hlam, hN, hSN0 (Set.mem_insert _ _),
    hSN0 (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
    mem_finiteAbrahamPoset_iff.mpr ⟨p, rfl⟩,
    hSN0 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))), hp_len, hp_f⟩

end Section2Completions

end Papers.arxiv_2409_09697
