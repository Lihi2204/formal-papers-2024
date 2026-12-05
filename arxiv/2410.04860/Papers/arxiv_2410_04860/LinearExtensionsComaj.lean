module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04860.ComajDefs
public import PaperLib.Combinatorics.OrderPolytope.FlagHVector
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Basic.Real.Basic

/-!
# Set-Valued Linear Extensions, Comajor Weights, and Ideal-Multichain Expectations

This module formalizes Section 6 of `arXiv:2410.04860` on $q$-enumeration of set-valued linear
extensions by $\mathrm{comaj}^{+k}$ and the $q$-distribution $\mu_{\mathcal{L}}^q$ on order-ideal
multichains: `downDegree`, `initialIdeal`, `IdealMultichain`, fiber enumeration
`card_maximal_tuples_eq_prod_downDegree`, Hopkins' permutation lemma (`permStatEquiv`), the exact
defect and diamond counterexample for `\label{eq:q-Lin_dist}` (`thetaExp_eq_remark19Exp_iff`,
`comaj_diamondCounterexample_ne_remark19Exp`), the normalizing-constant identity
(`sum_linearExtensions_thetaWeight`), and the expected down-degree product
(`expected_prod_downDegree_muLinQ`, `expected_prod_downDegree_muLinQ_real`).

## Main declarations

- `Papers.arxiv_2410_04860.downDegree`, `Papers.arxiv_2410_04860.initialIdeal`,
  `Papers.arxiv_2410_04860.IdealMultichain`,
  `Papers.arxiv_2410_04860.card_maximal_tuples_eq_prod_downDegree`.
- `Papers.arxiv_2410_04860.permStat`, `Papers.arxiv_2410_04860.permStatEquiv`,
  `Papers.arxiv_2410_04860.shiftedDescentSet`, `Papers.arxiv_2410_04860.thetaExp`,
  `Papers.arxiv_2410_04860.thetaWeight`, `Papers.arxiv_2410_04860.remark19Exp`,
  `Papers.arxiv_2410_04860.remark19Weight`,
  `Papers.arxiv_2410_04860.thetaExp_eq_remark19Exp_iff`,
  `Papers.arxiv_2410_04860.comaj_diamondCounterexample_ne_remark19Exp`.
- `Papers.arxiv_2410_04860.sum_linearExtensions_thetaWeight`,
  `Papers.arxiv_2410_04860.muLinWeight`, `Papers.arxiv_2410_04860.muLinNormConst`,
  `Papers.arxiv_2410_04860.muLinQ`,
  `Papers.arxiv_2410_04860.prod_downDegree_mul_muLinWeight_eq_sum_compat`,
  `Papers.arxiv_2410_04860.expected_prod_downDegree_muLinQ`,
  `Papers.arxiv_2410_04860.expected_prod_downDegree_muLinQ_real`.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860`,
Section 6,
lines 819–903).

## Formalization Notes

1. In `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860`, lines
   852–856, and line 863), the factored formula drops $n - j$ once per
   index $i$ with $t_i = j \in \mathrm{Des}(T)$ rather than once overall. On `Fin 2 × Fin 2` with
   row-major labeling, $k = 2$, $\mathrm{Des}(T) = \{2\}$, and $t = (2, 2)$, $\mathrm{comaj}^{+2}$
   is $5$ whereas `\label{eq:q-Lin_dist}` gives $3$ (`comaj_diamondCounterexample_ne_remark19Exp`).
   `thetaExp_eq_remark19Exp_iff` characterizes exact equality by non-repeated descents, while
   `sum_linearExtensions_thetaWeight` proves the summed proposition (line 859) unconditionally.
2. On line 880, equating $\mu_{\mathcal{L}}^q(\mathcal{I})$ with the unscaled sum over compatible
   $S \in \mathcal{L}^{+k}(P)$ omits the fiber factor $\prod_{j=1}^k \mathrm{ddeg}(I_j)$ (used on
   line 893); see `prod_downDegree_mul_muLinWeight_eq_sum_compat` and
   `muLinWeight_ne_sum_compat_diamond_nonempty`.
-/

public section

namespace Papers.arxiv_2410_04860

open Order

/-! ### Down-degree, initial order ideals, and multichain fibers -/

/-- The down-degree $\mathrm{ddeg}(I)$ of a finite subset $I \subseteq P$: the number of maximal
elements of $I$ in the induced order from $P$. -/
noncomputable def downDegree {P : Type*} [PartialOrder P] (I : Finset P) : ℕ := by
  classical
  exact (I.filter fun x ↦ ∀ y ∈ I, ¬ x < y).card

theorem downDegree_def {P : Type*} [PartialOrder P] (I : Finset P) :
    downDegree I =
      (@Finset.filter P (fun x ↦ ∀ y ∈ I, ¬ x < y) (Classical.decPred _) I).card := by
  classical
  dsimp [downDegree]; congr 1; ext x; simp only [Finset.mem_filter]

@[simp]
theorem downDegree_empty (P : Type*) [PartialOrder P] : downDegree (∅ : Finset P) = 0 := by
  classical simp [downDegree]

private lemma mem_and_forall_not_lt_iff_maximal {P : Type*} [PartialOrder P] {I : Finset P}
    {x : P} : (x ∈ I ∧ ∀ y ∈ I, ¬ x < y) ↔ Maximal (· ∈ I) x := by
  refine ⟨fun ⟨hx, hmax⟩ ↦ ⟨hx, fun y hy hxy ↦ ?_⟩, fun ⟨hx, hmax⟩ ↦ ⟨hx, fun y hy hxy ↦ ?_⟩⟩
  · exact (eq_or_lt_of_le hxy).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ False.elim (hmax y hy hlt)
  · exact hxy.ne (le_antisymm hxy.le (hmax hy hxy.le))

/-- `downDegree I` counts elements $x \in P$ satisfying `Maximal (· ∈ I) x`. -/
theorem downDegree_eq_card_maximal {P : Type*} [PartialOrder P] [Fintype P] (I : Finset P) :
    downDegree I =
      (@Finset.filter P (Maximal (· ∈ I)) (Classical.decPred _) Finset.univ).card := by
  rw [downDegree_def]; congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_and_forall_not_lt_iff_maximal

/-- The initial order ideal $\{p \in P \mid (T^{-1}(p)).\mathrm{val} < t\}$ of a bijection
$T : \mathrm{Fin}\,n \simeq P$ at threshold $t \in \mathbb{N}$. -/
noncomputable def initialIdeal {P : Type*} [Fintype P] {n : ℕ} (T : Fin n ≃ P) (t : ℕ) :
    Finset P := by
  classical
  exact Finset.univ.filter fun p : P ↦ (T.symm p).val < t

theorem initialIdeal_def {P : Type*} [Fintype P] {n : ℕ} (T : Fin n ≃ P) (t : ℕ) :
    initialIdeal T t =
      @Finset.filter P (fun p : P ↦ (T.symm p).val < t) (Classical.decPred _) Finset.univ := by
  classical ext p; simp [initialIdeal]

@[simp, grind =]
theorem mem_initialIdeal_iff {P : Type*} [Fintype P] {n : ℕ} {T : Fin n ≃ P} {t : ℕ} {p : P} :
    p ∈ initialIdeal T t ↔ (T.symm p).val < t := by
  classical simp [initialIdeal]

@[simp]
theorem initialIdeal_zero {P : Type*} [Fintype P] {n : ℕ} (T : Fin n ≃ P) :
    initialIdeal T 0 = ∅ := by ext p; simp

theorem initialIdeal_mono {P : Type*} [Fintype P] {n : ℕ} (T : Fin n ≃ P) {s t : ℕ}
    (hst : s ≤ t) : initialIdeal T s ⊆ initialIdeal T t :=
  fun _ hp ↦ mem_initialIdeal_iff.mpr (lt_of_lt_of_le (mem_initialIdeal_iff.mp hp) hst)

@[simp]
theorem card_initialIdeal {P : Type*} [Fintype P] {n : ℕ} (T : Fin n ≃ P) {t : ℕ}
    (ht : t ≤ n) : (initialIdeal T t).card = t := by
  classical
  have himg : (initialIdeal T t).image (fun p : P ↦ (T.symm p).val) = Finset.range t := by
    ext m; simp only [Finset.mem_image, mem_initialIdeal_iff, Finset.mem_range]
    exact ⟨by rintro ⟨p, hp, rfl⟩; exact hp,
      fun hm ↦ ⟨T ⟨m, lt_of_lt_of_le hm ht⟩, by simp [hm], by simp⟩⟩
  rw [← Finset.card_image_of_injective _ (fun _ _ h ↦ T.symm.injective (Fin.ext h)), himg,
    Finset.card_range]

theorem isLowerSet_initialIdeal {P : Type*} [PartialOrder P] [Fintype P] {n : ℕ}
    {T : Fin n ≃ P} (hT : T.IsLinearExtension) (t : ℕ) :
    IsLowerSet (initialIdeal T t : Set P) := by
  intro a b hba ha; rw [Finset.mem_coe, mem_initialIdeal_iff] at ha ⊢
  exact lt_of_le_of_lt (Fin.le_def.mp (hT.symm_le_of_le hba)) ha

/-- A multichain $\emptyset \subseteq I_1 \subseteq \dots \subseteq I_k \subseteq P$ of $k$ order
ideals (lower sets) of a poset $P$. -/
@[ext]
structure IdealMultichain (P : Type*) [PartialOrder P] (k : ℕ) where
  /-- The $k$ order ideals $I_1 \subseteq \dots \subseteq I_k$ of the multichain. -/
  ideals : Fin k → Finset P
  /-- Each $I_j$ is a lower set in $P$. -/
  isLowerSet : ∀ j : Fin k, IsLowerSet (ideals j : Set P)
  /-- Weak inclusion monotonicity $I_1 \subseteq \dots \subseteq I_k$. -/
  mono : Monotone ideals

namespace IdealMultichain

noncomputable instance instFintype (P : Type*) [PartialOrder P] [Fintype P] (k : ℕ) :
    Fintype (IdealMultichain P k) := by
  classical exact Fintype.ofInjective IdealMultichain.ideals fun _ _ h ↦ IdealMultichain.ext h

/-- Construct the order-ideal multichain $I_j = \mathrm{initialIdeal}\;T\;(t_j)$ determined by a
linear extension $T$ and weakly increasing thresholds $t$. -/
noncomputable def ofLinExt {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (T : Fin n ≃ P) (hT : T.IsLinearExtension) (t : Fin k → ℕ) (ht : Monotone t) :
    IdealMultichain P k where
  ideals j := initialIdeal T (t j)
  isLowerSet j := isLowerSet_initialIdeal hT (t j)
  mono _ _ hij := initialIdeal_mono T (ht hij)

@[simp]
theorem ideals_ofLinExt {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (T : Fin n ≃ P) (hT : T.IsLinearExtension) (t : Fin k → ℕ) (ht : Monotone t) (j : Fin k) :
    (ofLinExt T hT t ht).ideals j = initialIdeal T (t j) :=
  (rfl)

end IdealMultichain

/-- Remark (Section 6, lines 840–844): for any fixed bijection $T : \mathrm{Fin}\,n \simeq P$ and
thresholds $t : \mathrm{Fin}\,k \to \mathbb{N}$, the number of tuples $\overline{p} :
\mathrm{Fin}\,k \to P$ with each $p_j$ maximal in `initialIdeal T (t j)` equals
$\prod_{j=1}^k \mathrm{ddeg}(\mathrm{initialIdeal}\;T\;(t_j))$. -/
theorem card_maximal_tuples_eq_prod_downDegree {P : Type*} [PartialOrder P] [Fintype P]
    {n k : ℕ} (T : Fin n ≃ P) (t : Fin k → ℕ) :
    (@Finset.filter (Fin k → P)
        (fun p ↦ ∀ j : Fin k, Maximal (fun x : P ↦ (T.symm x).val < t j) (p j))
        (Classical.decPred _) Finset.univ).card =
      ∏ j : Fin k, downDegree (initialIdeal T (t j)) := by
  classical
  let M : Fin k → Finset P := fun j ↦ Finset.univ.filter (Maximal (· ∈ initialIdeal T (t j)))
  have hpi : @Finset.filter (Fin k → P)
      (fun p ↦ ∀ j : Fin k, Maximal (fun x : P ↦ (T.symm x).val < t j) (p j))
      (Classical.decPred _) Finset.univ = Fintype.piFinset M := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, M]
    refine forall_congr' fun j ↦ ?_
    rw [show (fun x : P ↦ x ∈ initialIdeal T (t j)) = (fun x : P ↦ (T.symm x).val < t j) from
      funext fun _ ↦ propext mem_initialIdeal_iff]
  rw [hpi, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun j _ ↦ (downDegree_eq_card_maximal (initialIdeal T (t j))).symm

/-! ### Hopkins' permutation lemma -/

/-- The statistic $\pi(X, t) = \#\{j \in X \mid j < t\} + (n - t \text{ if } t \notin X
\text{ else } 0)$ from `\label{lem:PermLemma}` on $X \subseteq \mathrm{Fin}(n + 1)$. -/
def permStat {n : ℕ} (X : Finset (Fin (n + 1))) (t : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(X.filter (· < t)).card + (if t ∈ X then 0 else n - t.val), by
    have hle : (X.filter (· < t)).card ≤ t.val :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ X))).trans_eq
        (SetValuedLinearExtension.card_univ_filter_lt_fin t)
    have ht : t.val < n + 1 := t.isLt
    split_ifs <;> omega⟩

@[simp]
theorem permStat_val {n : ℕ} (X : Finset (Fin (n + 1))) (t : Fin (n + 1)) :
    (permStat X t).val = (X.filter (· < t)).card + (if t ∈ X then 0 else n - t.val) :=
  (rfl)

private lemma card_filter_lt_lt_of_lt {α : Type*} [LinearOrder α] {S : Finset α} {a b : α}
    (ha : a ∈ S) (hlt : a < b) :
    (S.filter (· < a)).card < (S.filter (· < b)).card :=
  Finset.card_lt_card
    ⟨fun _ hx ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hlt⟩,
     fun hs ↦ (lt_irrefl a) (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨ha, hlt⟩))).2⟩

private lemma eq_of_card_filter_lt_eq {α : Type*} [LinearOrder α] {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S)
    (h : (S.filter (· < a)).card = (S.filter (· < b)).card) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd h (card_filter_lt_lt_of_lt ha hlt).ne
  · rfl
  · exact absurd h.symm (card_filter_lt_lt_of_lt hb hgt).ne

/-- Lemma 18: for every $X \subseteq \mathrm{Fin}(n + 1)$, `permStat X`
is a bijection on $\mathrm{Fin}(n + 1)$. -/
theorem bijective_permStat {n : ℕ} (X : Finset (Fin (n + 1))) :
    Function.Bijective (permStat X) := by
  refine Finite.injective_iff_bijective.mp fun t₁ t₂ hEq ↦ ?_
  set Y : Finset (Fin (n + 1)) := Finset.univ \ X
  have hdisj : Disjoint X Y := Finset.disjoint_sdiff
  have hunion : X ∪ Y = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ X)
  have hY : ∀ t : Fin (n + 1), t ∉ X →
      (permStat X t).val = n - (Y.filter (· < t)).card ∧ X.card ≤ (permStat X t).val ∧
        (Y.filter (· < t)).card ≤ n := by
    intro t htNotX
    have hsum_t : t.val = (X.filter (· < t)).card + (Y.filter (· < t)).card := by
      rw [← SetValuedLinearExtension.card_univ_filter_lt_fin t, ← hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    have htY : t ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htNotX⟩
    have hY_lt : (Y.filter (· < t)).card < Y.card :=
      Finset.card_lt_card ⟨Finset.filter_subset _ Y, fun hs ↦
        (lt_irrefl t) (Finset.mem_filter.mp (hs htY)).2⟩
    have hcard_XY : X.card + Y.card = n + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hp : (permStat X t).val = (X.filter (· < t)).card + (n - t.val) := by
      simp [permStat_val, htNotX]
    have ht_le : t.val ≤ n := Nat.lt_succ_iff.mp t.isLt
    exact ⟨by omega, by omega, by omega⟩
  have hX : ∀ t : Fin (n + 1), t ∈ X → (permStat X t).val < X.card := fun t htX ↦ by
    simp only [permStat_val, htX, ↓reduceIte, add_zero]
    exact Finset.card_lt_card ⟨Finset.filter_subset _ X, fun hs ↦
      (lt_irrefl t) (Finset.mem_filter.mp (hs htX)).2⟩
  have hval := congrArg Fin.val hEq
  by_cases h1 : t₁ ∈ X <;> by_cases h2 : t₂ ∈ X
  · simp only [permStat_val, h1, h2, ↓reduceIte, add_zero] at hval
    exact eq_of_card_filter_lt_eq h1 h2 hval
  · have := hX t₁ h1; have := (hY t₂ h2).2.1; omega
  · have := (hY t₁ h1).2.1; have := hX t₂ h2; omega
  · rcases hY t₁ h1 with ⟨f1, -, b1⟩
    rcases hY t₂ h2 with ⟨f2, -, b2⟩
    have ht₁Y : t₁ ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t₁, h1⟩
    have ht₂Y : t₂ ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t₂, h2⟩
    exact eq_of_card_filter_lt_eq ht₁Y ht₂Y (by omega)

/-- Permutation packaging `Equiv.Perm (Fin (n + 1))` of `permStat X`. -/
noncomputable def permStatEquiv {n : ℕ} (X : Finset (Fin (n + 1))) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (permStat X) (bijective_permStat X)

@[simp]
theorem permStatEquiv_apply {n : ℕ} (X : Finset (Fin (n + 1))) (t : Fin (n + 1)) :
    permStatEquiv X t = permStat X t :=
  (rfl)

/-! ### Weight $\vartheta_\omega(T, \overline{t})$ and Remark 19 -/

/-- The 1-indexed descent positions $\mathrm{Des}_\omega(T) \subseteq \{1, \dots, n - 1\}
\subseteq \mathrm{Fin}(n + 1)$ of a bijection $T : \mathrm{Fin}\,n \simeq P$. -/
def shiftedDescentSet {P : Type*} {n : ℕ} (ω : P ≃ Fin n) (T : Fin n ≃ P) :
    Finset (Fin (n + 1)) :=
  (Equiv.Perm.descentSet (T.trans ω)).map ⟨Fin.succ, Fin.succ_injective n⟩

theorem shiftedDescentSet_def {P : Type*} {n : ℕ} (ω : P ≃ Fin n) (T : Fin n ≃ P) :
    shiftedDescentSet ω T =
      (Equiv.Perm.descentSet (T.trans ω)).map ⟨Fin.succ, Fin.succ_injective n⟩ :=
  (rfl)

theorem pos_and_lt_of_mem_shiftedDescentSet {P : Type*} {n : ℕ} {ω : P ≃ Fin n}
    {T : Fin n ≃ P} {j : Fin (n + 1)} (hj : j ∈ shiftedDescentSet ω T) :
    0 < j.val ∧ j.val < n := by
  rcases Finset.mem_map.mp hj with ⟨v, hv, rfl⟩
  rcases (Equiv.Perm.isDescentAt_iff _ v).mp ((Equiv.Perm.mem_descentSet_iff _ v).mp hv) with
    ⟨hv_lt, _⟩
  exact ⟨Nat.succ_pos v.val, hv_lt⟩

theorem linExtComaj_eq_sum_shiftedDescentSet {P : Type*} {n : ℕ} (ω : P ≃ Fin n)
    (T : Fin n ≃ P) :
    linExtComaj ω T = ∑ j ∈ shiftedDescentSet ω T, (n - j.val) := by
  rw [linExtComaj_def, shiftedDescentSet_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change n - 1 - v.val = n - (v.val + 1); omega

/-- Subset-level comajor exponent contribution for any $D \subseteq \mathrm{Fin}(n + 1)$ and
threshold tuple $t : \mathrm{Fin}\,k \to \mathrm{Fin}(n + 1)$. -/
def subsetThetaExp {n k : ℕ} (D : Finset (Fin (n + 1))) (t : Fin k → Fin (n + 1)) : ℕ :=
  (∑ i : Fin k, (n - (t i).val)) +
    ∑ j ∈ D,
      if ∃ i : Fin k, t i = j then 0
      else (n - j.val) + (Finset.univ.filter fun i : Fin k ↦ j < t i).card

/-- The exponent $\mathrm{thetaExp}\;\omega\;T\;t$ of $\vartheta_\omega(T, \overline{t}) =
q^{\mathrm{comaj}^{+k}(S)}$. -/
def thetaExp {P : Type*} {n k : ℕ} (ω : P ≃ Fin n) (T : Fin n ≃ P)
    (t : Fin k → Fin (n + 1)) : ℕ :=
  k.choose 2 + subsetThetaExp (shiftedDescentSet ω T) t

theorem thetaExp_def {P : Type*} {n k : ℕ} (ω : P ≃ Fin n) (T : Fin n ≃ P)
    (t : Fin k → Fin (n + 1)) :
    thetaExp ω T t = k.choose 2 + subsetThetaExp (shiftedDescentSet ω T) t :=
  (rfl)

/-- The monomial weight $\vartheta_\omega(T, \overline{t}) = q^{\mathrm{thetaExp}\;\omega\;T\;t}$
over any commutative semiring $R$. -/
def thetaWeight {P R : Type*} [CommSemiring R] {n k : ℕ} (ω : P ≃ Fin n) (q : R)
    (T : Fin n ≃ P) (t : Fin k → Fin (n + 1)) : R :=
  q ^ thetaExp ω T t

theorem thetaWeight_def {P R : Type*} [CommSemiring R] {n k : ℕ} (ω : P ≃ Fin n) (q : R)
    (T : Fin n ≃ P) (t : Fin k → Fin (n + 1)) :
    thetaWeight ω q T t = q ^ thetaExp ω T t :=
  (rfl)

/-- For every compatible triple `X : SetValuedLinTriple P n k`, the set-valued comajor index of
`((tripleEquiv hcard k).symm X)` equals `thetaExp` evaluated at `X.linExt` and `X.thresholds`. -/
theorem comaj_tripleEquiv_symm_eq_thetaExp {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (ω : P ≃ Fin n) (X : SetValuedLinTriple P n k) :
    let hcard : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
    (((SetValuedLinearExtension.tripleEquiv hcard k).symm X).comaj
        (ω.trans (finCongr hcard.symm))) =
      thetaExp ω X.linExt
        (fun i : Fin k ↦ ⟨X.thresholds i, Nat.lt_succ_of_le (X.thresholds_le i)⟩) := by
  intro hcard
  rw [SetValuedLinearExtension.comaj_tripleEquiv_symm ω X, thetaExp_def]
  unfold subsetThetaExp
  rw [← add_assoc]; congr 1
  rw [shiftedDescentSet_def, Finset.sum_map, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  have hex : (∃ i : Fin k,
      (⟨X.thresholds i, Nat.lt_succ_of_le (X.thresholds_le i)⟩ : Fin (n + 1)) = v.succ) ↔
      ¬ ∀ i : Fin k, X.thresholds i ≠ v.val + 1 := by simp [Fin.ext_iff]
  by_cases hall : ∀ i : Fin k, X.thresholds i ≠ v.val + 1
  · have hno : ¬ ∃ i : Fin k,
        (⟨X.thresholds i, Nat.lt_succ_of_le (X.thresholds_le i)⟩ : Fin (n + 1)) = v.succ :=
      hex.not.mpr (not_not.mpr hall)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h, ite_eq_right_iff.mpr fun h ↦ absurd h hno]
    have hfilt : (Finset.univ.filter fun i : Fin k ↦ v.val + 1 ≤ X.thresholds i) =
        Finset.univ.filter fun i : Fin k ↦
          v.succ < (⟨X.thresholds i, Nat.lt_succ_of_le (X.thresholds_le i)⟩ : Fin (n + 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_succ]
      have := hall i; omega
    rw [hfilt, Fin.val_succ]; omega
  · have hyes := hex.mpr hall
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall, ite_eq_left_iff.mpr fun h ↦ absurd hyes h]

/-- For every set-valued linear extension `S : SetValuedLinearExtension P k`, `q ^ S.comaj` equals
`thetaWeight` of its underlying linear extension and threshold tuple. -/
theorem q_pow_comaj_eq_thetaWeight {P R : Type*} [PartialOrder P] [Fintype P] [CommSemiring R]
    {n k : ℕ} (ω : P ≃ Fin n) (q : R) (S : SetValuedLinearExtension P k) :
    let hcard : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
    let X := SetValuedLinearExtension.tripleEquiv hcard k S
    q ^ S.comaj (ω.trans (finCongr hcard.symm)) =
      thetaWeight ω q X.linExt
        (fun i : Fin k ↦ ⟨X.thresholds i, Nat.lt_succ_of_le (X.thresholds_le i)⟩) := by
  intro hcard X
  have hc := comaj_tripleEquiv_symm_eq_thetaExp ω X
  dsimp only [X] at hc
  rw [Equiv.symm_apply_apply] at hc
  rw [thetaWeight_def, hc]

/-- Extended threshold lower bound $t_{i-1}$ (with $t_0 = 0$) for `\label{eq:q-Lin_dist}`. -/
def thresholdLower {n k : ℕ} (t : Fin k → Fin (n + 1)) (i : Fin (k + 1)) : ℕ :=
  if h : i.val = 0 then 0 else (t ⟨i.val - 1, by omega⟩).val

/-- Extended threshold upper bound $t_i$ (with $t_{k+1} = n$) for `\label{eq:q-Lin_dist}`. -/
def thresholdUpper {n k : ℕ} (t : Fin k → Fin (n + 1)) (i : Fin (k + 1)) : ℕ :=
  if h : i.val < k then (t ⟨i.val, h⟩).val else n

/-- The exponent claimed in Remark 19 (`\label{eq:q-Lin_dist}`, lines 854–855). -/
def remark19Exp {P : Type*} {n k : ℕ} (ω : P ≃ Fin n) (T : Fin n ≃ P)
    (t : Fin k → Fin (n + 1)) : ℕ :=
  linExtComaj ω T + k.choose 2 +
    (∑ i : Fin k, if t i ∈ shiftedDescentSet ω T then 0 else n - (t i).val) +
    ∑ i : Fin (k + 1),
      (k - i.val) *
        ((shiftedDescentSet ω T).filter fun j ↦
          thresholdLower t i < j.val ∧ j.val < thresholdUpper t i).card

/-- The factored right-hand side of Remark 19 (`\label{eq:q-Lin_dist}`, line 855). -/
def remark19Weight {P R : Type*} [CommSemiring R] {n k : ℕ} (ω : P ≃ Fin n)
    (q : R) (T : Fin n ≃ P) (t : Fin k → Fin (n + 1)) : R :=
  q ^ (linExtComaj ω T + k.choose 2) *
    (∏ i : Fin k, q ^ (if t i ∈ shiftedDescentSet ω T then 0 else n - (t i).val)) *
    q ^ (∑ i : Fin (k + 1),
      (k - i.val) *
        ((shiftedDescentSet ω T).filter fun j ↦
          thresholdLower t i < j.val ∧ j.val < thresholdUpper t i).card)

theorem remark19Weight_eq_pow_remark19Exp {P R : Type*} [CommSemiring R] {n k : ℕ}
    (ω : P ≃ Fin n) (q : R) (T : Fin n ≃ P) (t : Fin k → Fin (n + 1)) :
    remark19Weight ω q T t = q ^ remark19Exp ω T t := by
  unfold remark19Weight remark19Exp
  rw [Finset.prod_pow_eq_pow_sum, ← pow_add, ← pow_add]

/-- Exact defect formula between the true exponent `thetaExp ω T t` and `remark19Exp ω T t` for
every weakly increasing threshold tuple $t$: each descent $j \in \mathrm{Des}_\omega(T)$ appearing
$m_j$ times in $t$ contributes an extra $(m_j - 1)(n - j)$ to `thetaExp`. -/
theorem thetaExp_eq_remark19Exp_add {P : Type*} {n k : ℕ} (ω : P ≃ Fin n) (T : Fin n ≃ P)
    {t : Fin k → Fin (n + 1)} (ht : Monotone t) :
    thetaExp ω T t =
      remark19Exp ω T t +
        ∑ j ∈ shiftedDescentSet ω T,
          ((Finset.univ.filter fun i : Fin k ↦ t i = j).card - 1) * (n - j.val) := by
  have hinterval_sum :
      (∑ i : Fin (k + 1),
          (k - i.val) *
            ((shiftedDescentSet ω T).filter fun j ↦
              thresholdLower t i < j.val ∧ j.val < thresholdUpper t i).card) =
        ∑ j ∈ shiftedDescentSet ω T,
          if ∃ r : Fin k, t r = j then 0
          else (Finset.univ.filter fun r : Fin k ↦ j < t r).card := by
    simp_rw [show ∀ i : Fin (k + 1),
        (k - i.val) *
            ((shiftedDescentSet ω T).filter fun j ↦
              thresholdLower t i < j.val ∧ j.val < thresholdUpper t i).card =
          ∑ j ∈ shiftedDescentSet ω T,
            if thresholdLower t i < j.val ∧ j.val < thresholdUpper t i then k - i.val else 0
      from fun i ↦ by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          mul_comm]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hjD ↦ ?_
    have hj_bounds := pos_and_lt_of_mem_shiftedDescentSet hjD
    by_cases hex : ∃ r : Fin k, t r = j
    · simp only [hex, ↓reduceIte]; rcases hex with ⟨r, hr⟩
      refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun ⟨hlo, hhi⟩ ↦ ?_
      by_cases hir : i.val ≤ r.val
      · have hik : i.val < k := lt_of_le_of_lt hir r.isLt
        simp only [thresholdUpper, hik, ↓reduceDIte] at hhi
        have := hr ▸ Fin.le_def.mp (ht (show (⟨i.val, hik⟩ : Fin k) ≤ r from hir)); omega
      · have hi0 : ¬ i.val = 0 := by omega
        simp only [thresholdLower, hi0, ↓reduceDIte] at hlo
        have := hr ▸ Fin.le_def.mp (ht (show r ≤ (⟨i.val - 1, by omega⟩ : Fin k) from
          Fin.le_def.mpr (by dsimp only; omega)))
        omega
    · simp only [hex, ↓reduceIte]
      have hall_ne : ∀ r : Fin k, t r ≠ j := not_exists.mp hex
      let c : ℕ := (Finset.univ.filter fun r : Fin k ↦ t r < j).card
      have hc_le : c ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      let i₀ : Fin (k + 1) := ⟨c, Nat.lt_succ_of_le hc_le⟩
      have hpart : c + (Finset.univ.filter fun r : Fin k ↦ j < t r).card = k := by
        rw [show (Finset.univ.filter fun r : Fin k ↦ j < t r) =
            Finset.univ.filter fun r : Fin k ↦ ¬ t r < j by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨not_lt_of_gt, fun h ↦ lt_of_le_of_ne (le_of_not_gt h) (hall_ne r).symm⟩]
        exact (Finset.card_filter_add_card_filter_not _).trans
          (Finset.card_univ.trans (Fintype.card_fin k))
      have h_i0_in : thresholdLower t i₀ < j.val ∧ j.val < thresholdUpper t i₀ := by
        refine ⟨?_, ?_⟩
        · simp only [thresholdLower, i₀]; split_ifs with hc0
          · exact hj_bounds.1
          · by_contra hge
            have hlt_j : j ≤ t ⟨c - 1, by omega⟩ := Fin.le_def.mpr (le_of_not_gt hge)
            have hle := (Finset.card_le_card (fun r hr ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ r, lt_of_not_ge fun hrc ↦
                not_lt_of_ge (hlt_j.trans (ht hrc)) (Finset.mem_filter.mp hr).2⟩ :
              (Finset.univ.filter fun r : Fin k ↦ t r < j) ⊆
                Finset.univ.filter (· < (⟨c - 1, by omega⟩ : Fin k)))).trans_eq
              (SetValuedLinearExtension.card_univ_filter_lt_fin (⟨c - 1, by omega⟩ : Fin k))
            change c ≤ c - 1 at hle; omega
        · simp only [thresholdUpper, i₀]; split_ifs with hck
          · by_contra hge
            have hlt_j : t ⟨c, hck⟩ < j :=
              lt_of_le_of_ne (Fin.le_def.mpr (le_of_not_gt hge)) (hall_ne ⟨c, hck⟩)
            let cFin : Fin k := ⟨c, hck⟩
            have hsub : insert cFin (Finset.univ.filter (· < cFin)) ⊆
                Finset.univ.filter fun r : Fin k ↦ t r < j := fun r hr ↦ by
              rcases Finset.mem_insert.mp hr with rfl | hr'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_j⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (ht (Finset.mem_filter.mp hr').2.le).trans_lt hlt_j⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp),
              SetValuedLinearExtension.card_univ_filter_lt_fin cFin] at hle
            change c + 1 ≤ c at hle; omega
          · exact hj_bounds.2
      rw [Finset.sum_eq_single i₀]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h_i0_in h]; change k - c = _; omega
      · intro i _ hne; refine ite_eq_right_iff.mpr fun ⟨hlo, hhi⟩ ↦ False.elim (hne ?_)
        rcases lt_trichotomy i i₀ with hlt | heq | hgt
        · have hik : i.val < k := lt_of_lt_of_le hlt hc_le
          have hc_pos : ¬ c = 0 := by have : i.val < c := hlt; omega
          have hlo0 := h_i0_in.1
          simp only [thresholdUpper, hik, ↓reduceDIte] at hhi
          simp only [thresholdLower, i₀, hc_pos, ↓reduceDIte] at hlo0
          have := Fin.le_def.mp (ht (show (⟨i.val, hik⟩ : Fin k) ≤ ⟨c - 1, by omega⟩ from
            Fin.mk_le_mk.mpr (by have : i.val < c := hlt; omega)))
          omega
        · exact heq
        · have hck : c < k := lt_of_lt_of_le hgt (Nat.le_of_lt_succ i.isLt)
          have hi_pos : ¬ i.val = 0 := by have : c < i.val := hgt; omega
          have hhi0 := h_i0_in.2
          simp only [thresholdUpper, i₀, hck, ↓reduceDIte] at hhi0
          simp only [thresholdLower, hi_pos, ↓reduceDIte] at hlo
          have := Fin.le_def.mp (ht (show (⟨c, hck⟩ : Fin k) ≤ ⟨i.val - 1, by omega⟩ from
            Fin.mk_le_mk.mpr (by have : c < i.val := hgt; omega)))
          omega
      · intro hi0; exact False.elim (hi0 (Finset.mem_univ i₀))
  have hsum_t : (∑ i : Fin k, (n - (t i).val)) =
      (∑ i : Fin k, if t i ∈ shiftedDescentSet ω T then 0 else n - (t i).val) +
        ∑ j ∈ shiftedDescentSet ω T,
          (Finset.univ.filter fun i : Fin k ↦ t i = j).card * (n - j.val) := by
    rw [show (∑ i : Fin k, (n - (t i).val)) =
        (∑ i : Fin k, if t i ∈ shiftedDescentSet ω T then 0 else n - (t i).val) +
          ∑ i : Fin k, if t i ∈ shiftedDescentSet ω T then n - (t i).val else 0 by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega]
    congr 1
    rw [show (∑ i : Fin k, if t i ∈ shiftedDescentSet ω T then n - (t i).val else 0) =
        ∑ i : Fin k, ∑ j ∈ shiftedDescentSet ω T, if t i = j then n - j.val else 0 from
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hiD : t i ∈ shiftedDescentSet ω T
        · simp only [hiD, ↓reduceIte]; rw [Finset.sum_eq_single (t i)]
          · simp
          · intro _ _ hne; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h.symm)
          · intro hnot; exact False.elim (hnot hiD)
        · simp only [hiD, ↓reduceIte]
          exact (Finset.sum_eq_zero fun j hjD ↦
            ite_eq_right_iff.mpr fun (heq : t i = j) ↦ False.elim (hiD (heq.symm ▸ hjD))).symm,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  unfold thetaExp subsetThetaExp remark19Exp
  rw [hinterval_sum, linExtComaj_eq_sum_shiftedDescentSet, hsum_t]
  have hD_combine :
      (∑ j ∈ shiftedDescentSet ω T,
          (Finset.univ.filter fun i : Fin k ↦ t i = j).card * (n - j.val)) +
        (∑ j ∈ shiftedDescentSet ω T, if ∃ i : Fin k, t i = j then 0
          else (n - j.val) + (Finset.univ.filter fun i : Fin k ↦ j < t i).card) =
      (∑ j ∈ shiftedDescentSet ω T, (n - j.val)) +
        (∑ j ∈ shiftedDescentSet ω T, if ∃ r : Fin k, t r = j then 0
          else (Finset.univ.filter fun r : Fin k ↦ j < t r).card) +
        ∑ j ∈ shiftedDescentSet ω T,
          ((Finset.univ.filter fun i : Fin k ↦ t i = j).card - 1) * (n - j.val) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hex : ∃ i : Fin k, t i = j
    · rcases hex with ⟨i₀, hi₀⟩
      have hpos : 1 ≤ (Finset.univ.filter fun i : Fin k ↦ t i = j).card :=
        Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
      have hex' : ∃ i : Fin k, t i = j := ⟨i₀, hi₀⟩
      have hmul : ((Finset.univ.filter fun i : Fin k ↦ t i = j).card - 1) * (n - j.val) +
          1 * (n - j.val) =
          (Finset.univ.filter fun i : Fin k ↦ t i = j).card * (n - j.val) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hpos]
      simp only [hex', ↓reduceIte, add_zero]; rw [one_mul] at hmul; omega
    · have hzero : (Finset.univ.filter fun i : Fin k ↦ t i = j).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦ not_exists.mp hex i)
      simp only [hex, hzero, ↓reduceIte]; omega
  omega

/-- Necessary and sufficient condition for Remark 19: for weakly
increasing thresholds $t$, `thetaExp ω T t = remark19Exp ω T t` holds if and only if no descent
$j \in \mathrm{Des}_\omega(T)$ appears more than once in $t$. -/
theorem thetaExp_eq_remark19Exp_iff {P : Type*} {n k : ℕ} (ω : P ≃ Fin n) (T : Fin n ≃ P)
    {t : Fin k → Fin (n + 1)} (ht : Monotone t) :
    thetaExp ω T t = remark19Exp ω T t ↔
      ∀ j ∈ shiftedDescentSet ω T, (Finset.univ.filter fun i : Fin k ↦ t i = j).card ≤ 1 := by
  rw [thetaExp_eq_remark19Exp_add ω T ht]
  have hzero_iff :
      (∑ j ∈ shiftedDescentSet ω T,
          ((Finset.univ.filter fun i : Fin k ↦ t i = j).card - 1) * (n - j.val) = 0) ↔
        ∀ j ∈ shiftedDescentSet ω T,
          (Finset.univ.filter fun i : Fin k ↦ t i = j).card ≤ 1 := by
    rw [Finset.sum_eq_zero_iff]
    refine forall_congr' fun j ↦ imp_congr_right fun hjD ↦ ?_
    have hj_lt := (pos_and_lt_of_mem_shiftedDescentSet hjD).2
    rw [Nat.mul_eq_zero]
    exact ⟨fun h ↦ by omega, fun h ↦ Or.inl (by omega)⟩
  exact ⟨fun h ↦ hzero_iff.mp (by omega), fun h ↦ by rw [hzero_iff.mpr h, add_zero]⟩

/-- Specialization of Remark 19 when no descent of $T$ is repeated in
$t$: `thetaWeight ω q T t = remark19Weight ω q T t`. -/
theorem thetaWeight_eq_remark19Weight_of_card_le_one {P R : Type*} [CommSemiring R] {n k : ℕ}
    (ω : P ≃ Fin n) (q : R) (T : Fin n ≃ P) {t : Fin k → Fin (n + 1)} (ht : Monotone t)
    (hdistinct : ∀ j ∈ shiftedDescentSet ω T,
      (Finset.univ.filter fun i : Fin k ↦ t i = j).card ≤ 1) :
    thetaWeight ω q T t = remark19Weight ω q T t := by
  rw [thetaWeight_def, remark19Weight_eq_pow_remark19Exp,
    (thetaExp_eq_remark19Exp_iff ω T ht).mpr hdistinct]

/-! #### Counterexample on the diamond poset `Fin 2 × Fin 2` at $k = 2, t = (2, 2)$ -/

@[instance_reducible]
private def instDecidableLTFinTwoProd : DecidableLT (Fin 2 × Fin 2) :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

/-- Linear extension of the 4-element diamond poset `Fin 2 × Fin 2` visiting
`(0, 0), (1, 0), (0, 1), (1, 1)` in order, with unique 1-indexed descent $2$ under
`Order.diamondRowLabeling`. -/
def diamondDescentTwoLinExt : Fin 4 ≃ Fin 2 × Fin 2 :=
  (Equiv.swap (1 : Fin 4) 2).trans Order.diamondRowLabeling.symm

theorem isLinearExtension_diamondDescentTwoLinExt :
    diamondDescentTwoLinExt.IsLinearExtension := by
  let _ : DecidableLT (Fin 2 × Fin 2) := instDecidableLTFinTwoProd
  rw [Equiv.isLinearExtension_iff_lt]
  change ∀ i j : Fin 4, diamondDescentTwoLinExt i < diamondDescentTwoLinExt j → i < j
  decide

/-- Compatible triple on `Fin 2 × Fin 2` at $k = 2$ with repeated descent threshold $t = (2, 2)$
and maximal element $(1, 0)$ of $I_1 = I_2 = \{(0, 0), (1, 0)\}$. -/
def diamondCounterexampleTriple : SetValuedLinTriple (Fin 2 × Fin 2) 4 2 where
  linExt := diamondDescentTwoLinExt
  isLinearExtension := isLinearExtension_diamondDescentTwoLinExt
  thresholds := fun _ ↦ 2
  thresholds_pos := fun _ ↦ by decide
  thresholds_le := fun _ ↦ by decide
  thresholds_mono := monotone_const
  cells := fun _ ↦ (1, 0)
  cells_maximal := fun _ ↦ by
    refine ⟨by change (diamondDescentTwoLinExt.symm (1, 0)).val < 2; decide, fun q hq hle ↦ ?_⟩
    have hq' : (diamondDescentTwoLinExt.symm q).val < 2 := hq
    rcases q with ⟨q1, q2⟩
    fin_cases q1 <;> fin_cases q2 <;> revert hq' hle <;> decide

private lemma shiftedDescentSet_diamondDescentTwoLinExt :
    shiftedDescentSet Order.diamondRowLabeling diamondDescentTwoLinExt = {2} := by
  ext j
  simp only [shiftedDescentSet_def, diamondDescentTwoLinExt, Finset.mem_map,
    Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff, Finset.mem_singleton]
  have htr : ((Equiv.swap (1 : Fin 4) 2).trans Order.diamondRowLabeling.symm).trans
      Order.diamondRowLabeling = Equiv.swap (1 : Fin 4) 2 := by ext x; simp
  rw [htr]; fin_cases j <;> decide

/-- On `diamondCounterexampleTriple` (`Fin 2 × Fin 2`, $n = 4, k = 2, t = (2, 2)$), the genuine
set-valued comajor index $\mathrm{comaj}^{+2}(S)$ is $5$. -/
theorem comaj_diamondCounterexample_eq_five :
    let hcard : Fintype.card (Fin 2 × Fin 2) = 4 :=
      (Fintype.card_congr Order.diamondRowLabeling).trans (Fintype.card_fin 4)
    (((SetValuedLinearExtension.tripleEquiv hcard 2).symm
        diamondCounterexampleTriple).comaj
        (Order.diamondRowLabeling.trans (finCongr hcard.symm))) = 5 := by
  intro hcard
  have hc := comaj_tripleEquiv_symm_eq_thetaExp Order.diamondRowLabeling
    diamondCounterexampleTriple
  dsimp only at hc; rw [hc]
  dsimp only [diamondCounterexampleTriple]
  unfold thetaExp subsetThetaExp
  rw [shiftedDescentSet_diamondDescentTwoLinExt]; decide

/-- On `diamondCounterexampleTriple` ($t = (2, 2)$), `remark19Exp` evaluates to $3$. -/
theorem remark19Exp_diamondCounterexample_eq_three :
    remark19Exp Order.diamondRowLabeling diamondDescentTwoLinExt (fun _ : Fin 2 ↦ (2 : Fin 5)) =
      3 := by
  have hcomaj : linExtComaj Order.diamondRowLabeling diamondDescentTwoLinExt = 2 := by
    rw [linExtComaj_eq_sum_shiftedDescentSet, shiftedDescentSet_diamondDescentTwoLinExt]; decide
  unfold remark19Exp
  rw [hcomaj, shiftedDescentSet_diamondDescentTwoLinExt]; decide

/-- Counterexample to unguarded Remark 19 (`\label{eq:q-Lin_dist}`, lines 852–856): on the
4-element diamond poset `Fin 2 × Fin 2` at $k = 2$ and repeated descent threshold $t = (2, 2)$, the
true set-valued comajor index is $5$ while Remark 19 gives $3$ ($5 \ne 3$). -/
theorem comaj_diamondCounterexample_ne_remark19Exp :
    let hcard : Fintype.card (Fin 2 × Fin 2) = 4 :=
      (Fintype.card_congr Order.diamondRowLabeling).trans (Fintype.card_fin 4)
    (((SetValuedLinearExtension.tripleEquiv hcard 2).symm
        diamondCounterexampleTriple).comaj
        (Order.diamondRowLabeling.trans (finCongr hcard.symm))) ≠
      remark19Exp Order.diamondRowLabeling diamondDescentTwoLinExt
        (fun _ : Fin 2 ↦ (2 : Fin 5)) := by
  intro hcard
  rw [show (((SetValuedLinearExtension.tripleEquiv hcard 2).symm
      diamondCounterexampleTriple).comaj
      (Order.diamondRowLabeling.trans (finCongr hcard.symm))) = 5 from
      comaj_diamondCounterexample_eq_five,
    remark19Exp_diamondCounterexample_eq_three]
  decide

/-! ### Normalizing constant identity (Proposition 20, lines 858–875) -/

/-- The finset $\mathcal{L}(P)$ of all linear extensions $T : \mathrm{Fin}\,n \simeq P$,
parameterized without `Decidable` typeclasses on $P$ via `Order.jordanHolderSet P ω`. -/
noncomputable def linearExtensions {P : Type*} [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) :
    Finset (Fin n ≃ P) :=
  (Order.jordanHolderSet P ω).map ((Equiv.refl (Fin n)).equivCongr ω.symm).toEmbedding

@[simp, grind =]
theorem mem_linearExtensions_iff {P : Type*} [PartialOrder P] {n : ℕ} {ω : P ≃ Fin n}
    {T : Fin n ≃ P} : T ∈ linearExtensions ω ↔ T.IsLinearExtension := by
  rw [linearExtensions, Finset.mem_map_equiv]
  have hsymm : ((Equiv.refl (Fin n)).equivCongr ω.symm).symm T = T.trans ω := by ext i; simp
  rw [hsymm, Order.mem_jordanHolderSet, Equiv.isLinearExtension_iff_strictMono_symm]
  exact ⟨fun h x y hxy ↦ by simpa only [Equiv.symm_trans_apply, Equiv.symm_apply_apply] using h hxy,
    fun h x y hxy ↦ by simpa only [Equiv.symm_trans_apply, Equiv.symm_apply_apply] using h hxy⟩

/-- The finset of weakly increasing threshold tuples $0 \le t_1 \le \dots \le t_k \le n$. -/
def monotoneThresholds (n k : ℕ) : Finset (Fin k → Fin (n + 1)) :=
  Finset.univ.filter Monotone

@[simp, grind =]
theorem mem_monotoneThresholds_iff {n k : ℕ} {t : Fin k → Fin (n + 1)} :
    t ∈ monotoneThresholds n k ↔ Monotone t := by
  simp [monotoneThresholds]

/-- Equation (874): summing $q^{t_1 + \dots + t_k}$ over all weakly increasing tuples
$0 \le t_1 \le \dots \le t_k \le n$ gives the Gaussian $q$-binomial $\qbinom{k + n}{k}_q$. -/
theorem sum_monotoneThresholds_pow_eq_qBinom {R : Type*} [CommSemiring R] (q : R) (n k : ℕ) :
    (∑ t ∈ monotoneThresholds n k, q ^ (∑ i : Fin k, (t i).val)) =
      QAnalogue.qBinom q (k + n) k := by
  have hmain : ∀ s n k : ℕ, n + k = s →
      (∑ t ∈ monotoneThresholds n k, q ^ (∑ i : Fin k, (t i).val)) =
        QAnalogue.qBinom q (k + n) k := by
    intro s; induction s with
    | zero =>
      intro n k hs; obtain ⟨rfl, rfl⟩ : n = 0 ∧ k = 0 := ⟨by omega, by omega⟩
      have huniq : monotoneThresholds 0 0 = {Fin.elim0} := by
        ext t; simp [Subsingleton.elim t Fin.elim0, monotone_iff_forall_lt]
      rw [huniq, Finset.sum_singleton]; simp
    | succ s ih =>
      intro n k hs; rcases k with _ | k
      · have huniq : monotoneThresholds n 0 = {Fin.elim0} := by
          ext t; simp [Subsingleton.elim t Fin.elim0, monotone_iff_forall_lt]
        rw [huniq, Finset.sum_singleton]; simp
      · rcases n with _ | n
        · have huniq : monotoneThresholds 0 (k + 1) = {fun _ ↦ 0} := by
            ext t; simp only [mem_monotoneThresholds_iff, Finset.mem_singleton]
            exact ⟨fun _ ↦ funext fun i ↦ Fin.eq_zero (t i), by rintro rfl; exact monotone_const⟩
          rw [huniq, Finset.sum_singleton]; simp
        · let S0 := (monotoneThresholds (n + 1) (k + 1)).filter fun t ↦ t 0 = 0
          let Spos := (monotoneThresholds (n + 1) (k + 1)).filter fun t ↦ t 0 ≠ 0
          rw [(Finset.filter_union_filter_not_eq (fun t : Fin (k + 1) → Fin (n + 1 + 1) ↦ t 0 = 0)
              (monotoneThresholds (n + 1) (k + 1))).symm,
            Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h0 hne ↦ hne h0)]
          have hS0 : (∑ t ∈ S0, q ^ (∑ i : Fin (k + 1), (t i).val)) =
              QAnalogue.qBinom q (k + (n + 1)) k := by
            rw [← ih (n + 1) k (by omega)]
            refine Finset.sum_bij (fun t _ ↦ fun j : Fin k ↦ t j.succ)
              (fun t ht ↦ mem_monotoneThresholds_iff.mpr fun _ _ hab ↦
                (mem_monotoneThresholds_iff.mp (Finset.mem_filter.mp ht).1)
                  (Fin.succ_le_succ_iff.mpr hab))
              (fun t₁ ht₁ t₂ ht₂ heq ↦ funext fun i ↦ Fin.cases
                (by rw [(Finset.mem_filter.mp ht₁).2, (Finset.mem_filter.mp ht₂).2])
                (fun j ↦ congrFun heq j) i) ?_
              (fun t ht ↦ by
                rw [Fin.sum_univ_succ, (Finset.mem_filter.mp ht).2, Fin.val_zero, zero_add])
            intro u hu
            refine ⟨Fin.cases 0 u, Finset.mem_filter.mpr ⟨mem_monotoneThresholds_iff.mpr ?_, rfl⟩,
              funext fun _ ↦ rfl⟩
            intro a b hab
            rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨_, rfl⟩
            · exact Fin.zero_le _
            · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨_, rfl⟩
              · exact absurd hab (by simp)
              · exact (mem_monotoneThresholds_iff.mp hu) (Fin.succ_le_succ_iff.mp hab)
          have hSpos : (∑ t ∈ Spos, q ^ (∑ i : Fin (k + 1), (t i).val)) =
              q ^ (k + 1) * QAnalogue.qBinom q ((k + 1) + n) (k + 1) := by
            rw [← ih n (k + 1) (by omega), Finset.mul_sum]
            have hpos_i : ∀ t ∈ Spos, ∀ i : Fin (k + 1), 0 < (t i).val := fun t ht i ↦
              lt_of_lt_of_le
                (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr (Finset.mem_filter.mp ht).2))
                (Fin.le_def.mp ((mem_monotoneThresholds_iff.mp (Finset.mem_filter.mp ht).1)
                  (Fin.zero_le i)))
            refine Finset.sum_bij
              (fun t ht ↦ fun i : Fin (k + 1) ↦
                ⟨(t i).val - 1, by have := (t i).isLt; have := hpos_i t ht i; omega⟩)
              (fun t ht ↦ mem_monotoneThresholds_iff.mpr fun a b hab ↦ Fin.le_def.mpr (by
                dsimp only
                have := Fin.le_def.mp ((mem_monotoneThresholds_iff.mp (Finset.mem_filter.mp ht).1)
                  hab); omega))
              (fun t₁ ht₁ t₂ ht₂ heq ↦ funext fun i ↦ Fin.ext (by
                have hv := congrArg (fun f ↦ (f i).val) heq; dsimp only at hv
                have := hpos_i t₁ ht₁ i; have := hpos_i t₂ ht₂ i; omega)) ?_
              (fun t ht ↦ by
                rw [← pow_add]; congr 1
                calc (∑ i : Fin (k + 1), (t i).val)
                    = ∑ i : Fin (k + 1), (1 + ((t i).val - 1)) :=
                      Finset.sum_congr rfl fun i _ ↦ by have := hpos_i t ht i; omega
                  _ = (k + 1) + ∑ i : Fin (k + 1), ((t i).val - 1) := by
                      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                        Fintype.card_fin, smul_eq_mul, mul_one])
            intro u hu
            refine ⟨fun i ↦ ⟨(u i).val + 1, by have := (u i).isLt; omega⟩,
              Finset.mem_filter.mpr ⟨mem_monotoneThresholds_iff.mpr fun a b hab ↦ Fin.le_def.mpr
                (by dsimp only; have := Fin.le_def.mp ((mem_monotoneThresholds_iff.mp hu) hab)
                    omega),
                Fin.val_ne_zero_iff.mp (by dsimp only; omega)⟩, funext fun _ ↦ Fin.ext rfl⟩
          rw [hS0, hSpos, show (k + 1) + (n + 1) = ((k + 1) + n) + 1 by omega,
            show k + (n + 1) = (k + 1) + n by omega, QAnalogue.qBinom_succ_succ, add_comm]
  exact hmain (n + k) n k rfl

/-- Complemented form of equation (874): summing $q^{\sum_{i=1}^k (n - t_i)}$ over weakly
increasing $0 \le t_1 \le \dots \le t_k \le n$ also equals $\qbinom{k + n}{k}_q$. -/
theorem sum_monotoneThresholds_pow_sub_eq_qBinom {R : Type*} [CommSemiring R] (q : R) (n k : ℕ) :
    (∑ t ∈ monotoneThresholds n k, q ^ (∑ i : Fin k, (n - (t i).val))) =
      QAnalogue.qBinom q (k + n) k := by
  rw [← sum_monotoneThresholds_pow_eq_qBinom q n k]
  refine Finset.sum_bij (fun t _ ↦ fun i : Fin k ↦ (t i.rev).rev)
    (fun t ht ↦ mem_monotoneThresholds_iff.mpr fun _ _ hab ↦
      Fin.rev_le_rev.mpr ((mem_monotoneThresholds_iff.mp ht) (Fin.rev_le_rev.mpr hab)))
    (fun _ _ _ _ heq ↦ funext fun i ↦ by simpa using congrArg Fin.rev (congrFun heq i.rev))
    (fun u hu ↦ ⟨fun i ↦ (u i.rev).rev, mem_monotoneThresholds_iff.mpr fun _ _ hab ↦
      Fin.rev_le_rev.mpr ((mem_monotoneThresholds_iff.mp hu) (Fin.rev_le_rev.mpr hab)),
      funext fun _ ↦ by simp⟩)
    (fun t _ ↦ congrArg (q ^ ·) ?_)
  rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin k ↦ ((t i.rev).rev).val)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]; omega

private def suffixShiftFwd {n k : ℕ} (d : Fin (n + 1))
    (t : Fin k → Fin (n + 1)) : Fin k → Fin (n + 1) :=
  if ∃ i₀ : Fin k, t i₀ = d then
    fun i ↦ if t i < d then t i else if h : i.val + 1 < k then t ⟨i.val + 1, h⟩ else Fin.last n
  else
    fun i ↦ if t i < d then t i else ⟨(t i).val - 1, by have := (t i).isLt; omega⟩

private lemma monotone_suffixShiftFwd {n k : ℕ} {d : Fin (n + 1)}
    {t : Fin k → Fin (n + 1)} (ht : Monotone t) : Monotone (suffixShiftFwd d t) := by
  intro a b hab; rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · unfold suffixShiftFwd
    by_cases hex : ∃ i₀ : Fin k, t i₀ = d
    · simp only [hex, ↓reduceIte]
      by_cases htb : t b < d
      · simp [(ht hab).trans_lt htb, htb, ht hab]
      · by_cases hta : t a < d
        · simp only [hta, htb, ↓reduceIte]; split_ifs with hb1
          · exact hta.le.trans
              ((le_of_not_gt htb).trans (ht (Fin.mk_le_mk.mpr (Nat.le_succ b.val))))
          · exact Fin.le_last _
        · have ha1 : a.val + 1 < k := by have : a.val < b.val := hlt; have := b.isLt; omega
          simp only [hta, htb, ↓reduceIte, ha1, ↓reduceDIte]; split_ifs with hb1
          · exact ht (Fin.mk_le_mk.mpr (Nat.add_le_add_right (Fin.lt_def.mp hlt).le 1))
          · exact Fin.le_last _
    · simp only [hex, ↓reduceIte]
      have hall_ne : ∀ i : Fin k, t i ≠ d := not_exists.mp hex
      by_cases htb : t b < d
      · simp [(ht hab).trans_lt htb, htb, ht hab]
      · have hdb : d < t b := lt_of_le_of_ne (le_of_not_gt htb) (hall_ne b).symm
        by_cases hta : t a < d
        · simp only [hta, htb, ↓reduceIte]; apply Fin.le_def.mpr; change (t a).val ≤ (t b).val - 1
          have : d.val < (t b).val := hdb; have : (t a).val < d.val := hta; omega
        · simp only [hta, htb, ↓reduceIte]; apply Fin.le_def.mpr
          change (t a).val - 1 ≤ (t b).val - 1; have := Fin.le_def.mp (ht hab); omega

private lemma suffixShiftFwd_lt_iff {n k : ℕ} {d : Fin (n + 1)} (hd : d.val < n)
    {t : Fin k → Fin (n + 1)} (ht : Monotone t) (i : Fin k) :
    (suffixShiftFwd d t i < d ↔ t i < d) ∧ (t i < d → suffixShiftFwd d t i = t i) := by
  unfold suffixShiftFwd
  by_cases hex : ∃ i₀ : Fin k, t i₀ = d
  · simp only [hex, ↓reduceIte]
    by_cases hti : t i < d
    · simp [hti]
    · simp only [hti, ↓reduceIte, false_implies, and_true, iff_false, not_lt]; split_ifs with hi1
      · exact (le_of_not_gt hti).trans (ht (Fin.mk_le_mk.mpr (Nat.le_succ i.val)))
      · exact Fin.le_def.mpr hd.le
  · simp only [hex, ↓reduceIte]
    have hall_ne : ∀ m : Fin k, t m ≠ d := not_exists.mp hex
    by_cases hti : t i < d
    · simp [hti]
    · simp only [hti, ↓reduceIte, false_implies, and_true, iff_false, not_lt]
      apply Fin.le_def.mpr; change d.val ≤ (t i).val - 1
      have : d.val < (t i).val :=
        lt_of_le_of_ne (le_of_not_gt hti) (Fin.val_ne_of_ne (hall_ne i)).symm
      omega

private lemma exists_last_suffixShiftFwd_iff {n k : ℕ} {d : Fin (n + 1)} (hd : d.val < n)
    {t : Fin k → Fin (n + 1)} (ht : Monotone t) :
    (∃ i : Fin k, suffixShiftFwd d t i = Fin.last n) ↔ ∃ i₀ : Fin k, t i₀ = d := by
  unfold suffixShiftFwd
  by_cases hex : ∃ i₀ : Fin k, t i₀ = d
  · simp only [hex, ↓reduceIte, iff_true]; rcases hex with ⟨i₀, hi₀⟩
    let lastIdx : Fin k := ⟨k - 1, by have := i₀.isLt; omega⟩
    have hle : d ≤ t lastIdx :=
      hi₀ ▸ ht (show i₀ ≤ lastIdx from Fin.mk_le_mk.mpr (by have := i₀.isLt; omega))
    exact ⟨lastIdx, by simp [not_lt_of_ge hle, show ¬ lastIdx.val + 1 < k by simp [lastIdx]; omega]⟩
  · simp only [hex, ↓reduceIte, iff_false]; rintro ⟨i, hi⟩
    have hall_ne : ∀ j : Fin k, t j ≠ d := not_exists.mp hex
    by_cases hti : t i < d
    · simp only [hti, ↓reduceIte] at hi
      have hlt : (t i).val < d.val := hti; rw [hi, Fin.val_last] at hlt; omega
    · simp only [hti, ↓reduceIte] at hi
      have : d.val < (t i).val :=
        lt_of_le_of_ne (le_of_not_gt hti) (Fin.val_ne_of_ne (hall_ne i)).symm
      have hv : (t i).val - 1 = n := by simpa [Fin.val_last] using congrArg Fin.val hi
      have := (t i).isLt; omega

private lemma injOn_suffixShiftFwd {n k : ℕ} {d : Fin (n + 1)} (hd : d.val < n) :
    Set.InjOn (suffixShiftFwd d) (monotoneThresholds n k : Set (Fin k → Fin (n + 1))) := by
  intro t₁ ht₁m t₂ ht₂m hEq
  have ht₁ := mem_monotoneThresholds_iff.mp (Finset.mem_coe.mp ht₁m)
  have ht₂ := mem_monotoneThresholds_iff.mp (Finset.mem_coe.mp ht₂m)
  have hex_iff : (∃ i₀ : Fin k, t₁ i₀ = d) ↔ (∃ i₀ : Fin k, t₂ i₀ = d) := by
    rw [← exists_last_suffixShiftFwd_iff hd ht₁, ← exists_last_suffixShiftFwd_iff hd ht₂, hEq]
  by_cases hex₁ : ∃ i₀ : Fin k, t₁ i₀ = d
  · have hex₂ := hex_iff.mp hex₁; funext i
    have hlt_eq : t₁ i < d ↔ t₂ i < d := by
      rw [← (suffixShiftFwd_lt_iff hd ht₁ i).1, ← (suffixShiftFwd_lt_iff hd ht₂ i).1, hEq]
    by_cases hti : t₁ i < d
    · rw [← (suffixShiftFwd_lt_iff hd ht₁ i).2 hti,
        ← (suffixShiftFwd_lt_iff hd ht₂ i).2 (hlt_eq.mp hti), hEq]
    · by_cases hi0 : i.val = 0
      · rcases hex₁ with ⟨a, ha⟩; rcases hex₂ with ⟨b, hb⟩
        exact (le_antisymm (ha ▸ ht₁ (Fin.le_def.mpr (by omega))) (le_of_not_gt hti)).trans
          (le_antisymm (hb ▸ ht₂ (Fin.le_def.mpr (by omega)))
            (le_of_not_gt (hlt_eq.not.mp hti))).symm
      · let prev : Fin k := ⟨i.val - 1, by omega⟩
        have hprev_iff : t₁ prev < d ↔ t₂ prev < d := by
          rw [← (suffixShiftFwd_lt_iff hd ht₁ prev).1,
            ← (suffixShiftFwd_lt_iff hd ht₂ prev).1, hEq]
        by_cases hp1 : t₁ prev < d
        · rcases hex₁ with ⟨a, ha⟩; rcases hex₂ with ⟨b, hb⟩
          have hia : i ≤ a := le_of_not_gt fun hgt ↦
            not_lt_of_ge (ha ▸ ht₁ (show a ≤ prev from by
              change a.val ≤ i.val - 1; have : a.val < i.val := hgt; omega)) hp1
          have hib : i ≤ b := le_of_not_gt fun hgt ↦
            not_lt_of_ge (hb ▸ ht₂ (show b ≤ prev from by
              change b.val ≤ i.val - 1; have : b.val < i.val := hgt; omega)) (hprev_iff.mp hp1)
          exact (le_antisymm (ha ▸ ht₁ hia) (le_of_not_gt hti)).trans
            (le_antisymm (hb ▸ ht₂ hib) (le_of_not_gt (hlt_eq.not.mp hti))).symm
        · have hp2 := hprev_iff.not.mp hp1
          have hprev_k : prev.val + 1 < k := by dsimp [prev]; have := i.isLt; omega
          have hval := congrFun hEq prev; unfold suffixShiftFwd at hval
          simp only [hex₁, hex₂, ↓reduceIte, hp1, hp2, hprev_k, ↓reduceDIte] at hval
          simpa [show (⟨prev.val + 1, hprev_k⟩ : Fin k) = i by ext; dsimp [prev]; omega] using hval
  · have hex₂ := hex_iff.not.mp hex₁; funext i
    have hlt_eq : t₁ i < d ↔ t₂ i < d := by
      rw [← (suffixShiftFwd_lt_iff hd ht₁ i).1, ← (suffixShiftFwd_lt_iff hd ht₂ i).1, hEq]
    by_cases hti : t₁ i < d
    · rw [← (suffixShiftFwd_lt_iff hd ht₁ i).2 hti,
        ← (suffixShiftFwd_lt_iff hd ht₂ i).2 (hlt_eq.mp hti), hEq]
    · have ht₂i := hlt_eq.not.mp hti
      have hgt₁ : d.val < (t₁ i).val :=
        lt_of_le_of_ne (le_of_not_gt hti) (Fin.val_ne_of_ne (not_exists.mp hex₁ i)).symm
      have hgt₂ : d.val < (t₂ i).val :=
        lt_of_le_of_ne (le_of_not_gt ht₂i) (Fin.val_ne_of_ne (not_exists.mp hex₂ i)).symm
      have hval := congrArg Fin.val (congrFun hEq i); unfold suffixShiftFwd at hval
      simp only [hex₁, hex₂, ↓reduceIte, hti, ht₂i] at hval; exact Fin.ext (by omega)

private lemma image_suffixShiftFwd {n k : ℕ} {d : Fin (n + 1)} (hd : d.val < n) :
    (monotoneThresholds n k).image (suffixShiftFwd d) = monotoneThresholds n k := by
  refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_)
    (by rw [Finset.card_image_of_injOn (injOn_suffixShiftFwd hd)])
  rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
  exact mem_monotoneThresholds_iff.mpr (monotone_suffixShiftFwd (mem_monotoneThresholds_iff.mp ht))

private lemma subsetThetaExp_erase_max {n k : ℕ} {D : Finset (Fin (n + 1))}
    {d : Fin (n + 1)} (hd_mem : d ∈ D) (hd_max : ∀ j ∈ D, j ≤ d) (hd_lt : d.val < n)
    {t : Fin k → Fin (n + 1)} (ht : Monotone t) :
    subsetThetaExp D t =
      (n - d.val) + subsetThetaExp (D.erase d) (suffixShiftFwd d t) := by
  have herase_eq :
      (∑ j ∈ D.erase d,
          if ∃ i : Fin k, t i = j then 0
          else (n - j.val) + (Finset.univ.filter fun i : Fin k ↦ j < t i).card) =
        ∑ j ∈ D.erase d,
          if ∃ i : Fin k, suffixShiftFwd d t i = j then 0
          else (n - j.val) +
            (Finset.univ.filter fun i : Fin k ↦ j < suffixShiftFwd d t i).card := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < d := lt_of_le_of_ne (hd_max j (Finset.mem_of_mem_erase hj))
      (Finset.ne_of_mem_erase hj)
    have hex_eq : (∃ i : Fin k, t i = j) ↔ (∃ i : Fin k, suffixShiftFwd d t i = j) :=
      exists_congr fun i ↦ by
        by_cases hti : t i < d
        · rw [(suffixShiftFwd_lt_iff hd_lt ht i).2 hti]
        · have hui := (suffixShiftFwd_lt_iff hd_lt ht i).1.not.mpr hti
          exact ⟨fun heq ↦ False.elim (hti (heq ▸ hj_lt)),
            fun heq ↦ False.elim (hui (heq ▸ hj_lt))⟩
    have hfilt_eq : (Finset.univ.filter fun i : Fin k ↦ j < t i) =
        Finset.univ.filter fun i : Fin k ↦ j < suffixShiftFwd d t i := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hti : t i < d
      · rw [(suffixShiftFwd_lt_iff hd_lt ht i).2 hti]
      · have hui := (suffixShiftFwd_lt_iff hd_lt ht i).1.not.mpr hti
        exact ⟨fun _ ↦ hj_lt.trans_le (le_of_not_gt hui),
          fun _ ↦ hj_lt.trans_le (le_of_not_gt hti)⟩
    by_cases hj_ex : ∃ i : Fin k, t i = j
    · simp only [hj_ex, hex_eq.mp hj_ex, ↓reduceIte]
    · simp only [hj_ex, hex_eq.not.mp hj_ex, ↓reduceIte, hfilt_eq]
  unfold subsetThetaExp
  rw [← Finset.insert_erase hd_mem, Finset.sum_insert (Finset.notMem_erase d D),
    Finset.erase_insert (Finset.notMem_erase d D), herase_eq]
  suffices hhead :
      (∑ i : Fin k, (n - (t i).val)) +
          (if ∃ i : Fin k, t i = d then 0
           else (n - d.val) + (Finset.univ.filter fun i : Fin k ↦ d < t i).card) =
        (n - d.val) + ∑ i : Fin k, (n - (suffixShiftFwd d t i).val) by omega
  by_cases hex : ∃ i₀ : Fin k, t i₀ = d
  · simp only [hex, ↓reduceIte, add_zero]; rcases hex with ⟨i₀, hi₀⟩
    let c : ℕ := (Finset.univ.filter fun i : Fin k ↦ t i < d).card
    have hc_lt : c < k := by
      simpa using (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hs ↦
        (lt_irrefl d) (hi₀ ▸ (Finset.mem_filter.mp (hs (Finset.mem_univ i₀))).2)⟩ :
        (Finset.univ.filter fun i : Fin k ↦ t i < d).card < (Finset.univ : Finset (Fin k)).card)
    let r : Fin k := ⟨c, hc_lt⟩
    have hlt_r_iff : ∀ i : Fin k, t i < d ↔ i < r := fun i ↦ by
      refine ⟨fun hti ↦ lt_of_not_ge fun hri ↦ ?_, fun hir ↦ by_contra fun hge ↦ ?_⟩
      · have hsub : insert r (Finset.univ.filter (· < r)) ⊆
            Finset.univ.filter fun m : Fin k ↦ t m < d := fun m hm ↦ by
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ht hri).trans_lt hti⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (ht ((Finset.mem_filter.mp hm').2.le.trans hri)).trans_lt hti⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp),
          SetValuedLinearExtension.card_univ_filter_lt_fin r] at hle
        change c + 1 ≤ c at hle; omega
      · have hsub : (Finset.univ.filter fun m : Fin k ↦ t m < d) ⊆
            Finset.univ.filter (· < i) := fun m hm ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ m, lt_of_not_ge fun him ↦
            not_lt_of_ge ((le_of_not_gt hge).trans (ht him)) (Finset.mem_filter.mp hm).2⟩
        have hle := (Finset.card_le_card hsub).trans_eq
          (SetValuedLinearExtension.card_univ_filter_lt_fin i)
        have : i.val < c := hir; change c ≤ i.val at hle; omega
    have htr_eq : t r = d := le_antisymm
      (hi₀ ▸ ht (le_of_not_gt ((hlt_r_iff i₀).not.mp (by rw [hi₀]; exact lt_irrefl d))))
      (le_of_not_gt ((hlt_r_iff r).not.mpr (lt_irrefl r)))
    let g : Fin (k + 1) → ℕ := fun m ↦ if hm : m.val < k then n - (t ⟨m.val, hm⟩).val else 0
    have hg_sum : (∑ m : Fin (k + 1), g m) = ∑ i : Fin k, (n - (t i).val) := by
      rw [Fin.sum_univ_castSucc, show g (Fin.last k) = 0 by simp [g], add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [g]
    rw [← hg_sum, Fin.sum_univ_succAbove g r.castSucc,
      show g r.castSucc = n - d.val by simp [g, htr_eq]]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hex' : ∃ i₀ : Fin k, t i₀ = d := ⟨i₀, hi₀⟩
    by_cases hir : i < r
    · have hti : t i < d := (hlt_r_iff i).mpr hir
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hir)]
      simp only [g, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]
      unfold suffixShiftFwd; simp [hex', hti]
    · have hti : ¬ t i < d := (hlt_r_iff i).not.mpr hir
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (le_of_not_gt hir))]
      simp only [g, Fin.val_succ]
      unfold suffixShiftFwd; simp only [hex', ↓reduceIte, hti]
      by_cases hi1 : i.val + 1 < k <;> simp [hi1]
  · simp only [hex, ↓reduceIte]
    have hall_ne : ∀ i : Fin k, t i ≠ d := not_exists.mp hex
    rw [show (Finset.univ.filter fun i : Fin k ↦ d < t i).card =
        ∑ i : Fin k, if d < t i then 1 else 0 by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]]
    suffices hsum : (∑ i : Fin k, (n - (t i).val)) + (∑ i : Fin k, if d < t i then 1 else 0) =
        ∑ i : Fin k, (n - (suffixShiftFwd d t i).val) by omega
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold suffixShiftFwd; simp only [hex, ↓reduceIte]
    by_cases hti : t i < d
    · simp [hti, not_lt_of_gt hti]
    · have hgt : d < t i := lt_of_le_of_ne (le_of_not_gt hti) (hall_ne i).symm
      simp only [hti, hgt, ↓reduceIte]
      change (n - (t i).val) + 1 = n - ((t i).val - 1)
      have : d.val < (t i).val := hgt; have := (t i).isLt; omega

private lemma sum_monotoneThresholds_subsetThetaExp {R : Type*} [CommSemiring R]
    (q : R) {n k : ℕ} (D : Finset (Fin (n + 1))) (hD_lt : ∀ j ∈ D, j.val < n) :
    (∑ t ∈ monotoneThresholds n k, q ^ subsetThetaExp D t) =
      q ^ (∑ j ∈ D, (n - j.val)) * QAnalogue.qBinom q (k + n) k := by
  have hrec : ∀ c : ℕ, ∀ D : Finset (Fin (n + 1)), D.card = c → (∀ j ∈ D, j.val < n) →
      (∑ t ∈ monotoneThresholds n k, q ^ subsetThetaExp D t) =
        q ^ (∑ j ∈ D, (n - j.val)) * QAnalogue.qBinom q (k + n) k := by
    intro c; induction c with
    | zero =>
      intro D hc _; have hD0 := Finset.card_eq_zero.mp hc; subst hD0
      simp_rw [show ∀ t : Fin k → Fin (n + 1), subsetThetaExp ∅ t = ∑ i : Fin k, (n - (t i).val)
        from fun _ ↦ by simp [subsetThetaExp]]
      rw [Finset.sum_empty, pow_zero, one_mul, sum_monotoneThresholds_pow_sub_eq_qBinom]
    | succ c ih =>
      intro D hc hD
      have hne : D.Nonempty := Finset.card_pos.mp (by omega)
      let d : Fin (n + 1) := D.max' hne
      have hd_mem : d ∈ D := Finset.max'_mem D hne
      have hd_lt : d.val < n := hD d hd_mem
      rw [Finset.sum_congr rfl (fun t ht ↦ by
        rw [subsetThetaExp_erase_max hd_mem (fun j hj ↦ Finset.le_max' D j hj) hd_lt
          (mem_monotoneThresholds_iff.mp ht), pow_add]), ← Finset.mul_sum]
      have himg_sum :
          (∑ t ∈ monotoneThresholds n k, q ^ subsetThetaExp (D.erase d) (suffixShiftFwd d t)) =
            ∑ u ∈ monotoneThresholds n k, q ^ subsetThetaExp (D.erase d) u := by
        conv_rhs => rw [← image_suffixShiftFwd (k := k) hd_lt]
        rw [Finset.sum_image (injOn_suffixShiftFwd hd_lt)]
      have hsum_D : (n - d.val) + ∑ j ∈ D.erase d, (n - j.val) = ∑ j ∈ D, (n - j.val) := by
        have hins := Finset.sum_insert (f := fun j : Fin (n + 1) ↦ n - j.val)
          (Finset.notMem_erase d D)
        rw [Finset.insert_erase hd_mem] at hins; exact hins.symm
      rw [himg_sum, ih (D.erase d) (by rw [Finset.card_erase_of_mem hd_mem]; omega)
        (fun j hj ↦ hD j (Finset.mem_of_mem_erase hj)), ← mul_assoc, ← pow_add, hsum_D]
  exact hrec D.card D rfl hD_lt

/-- Per-linear-extension identity (Section 6, lines 867–870): for any bijection
$T : \mathrm{Fin}\,n \simeq P$, summing $\vartheta_\omega(T, \overline{t})$ over all weakly
increasing tuples $0 \le t_1 \le \dots \le t_k \le n$ yields
$q^{\mathrm{comaj}_\omega(T) + \binom{k}{2}} \qbinom{k + n}{k}_q$. -/
theorem sum_monotoneThresholds_thetaWeight {P R : Type*} [CommSemiring R] {n k : ℕ}
    (ω : P ≃ Fin n) (q : R) (T : Fin n ≃ P) :
    (∑ t ∈ monotoneThresholds n k, thetaWeight ω q T t) =
      q ^ (linExtComaj ω T + k.choose 2) * QAnalogue.qBinom q (k + n) k := by
  rw [show (∑ t ∈ monotoneThresholds n k, thetaWeight ω q T t) =
      q ^ k.choose 2 * ∑ t ∈ monotoneThresholds n k,
        q ^ subsetThetaExp (shiftedDescentSet ω T) t by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [thetaWeight_def, thetaExp_def, pow_add],
    sum_monotoneThresholds_subsetThetaExp q (shiftedDescentSet ω T)
      (fun _ hj ↦ (pos_and_lt_of_mem_shiftedDescentSet hj).2),
    ← linExtComaj_eq_sum_shiftedDescentSet, ← mul_assoc, ← pow_add, add_comm (k.choose 2)]

/-- Proposition 20 (Section 6, line 859):
$$\sum_{T \in \mathcal{L}(P)} \sum_{0 \le t_1 \le \dots \le t_k \le n} \vartheta_\omega(T,
\overline{t}) = q^{\binom{k}{2}} \cdot \qbinom{k + n}{k}_q \cdot \sum_{T \in \mathcal{L}(P)}
q^{\mathrm{comaj}_\omega(T)}.$$ -/
theorem sum_linearExtensions_thetaWeight {P R : Type*} [PartialOrder P] [CommSemiring R]
    {n k : ℕ} (ω : P ≃ Fin n) (q : R) :
    (∑ T ∈ linearExtensions ω, ∑ t ∈ monotoneThresholds n k, thetaWeight ω q T t) =
      q ^ k.choose 2 * QAnalogue.qBinom q (k + n) k *
        ∑ T ∈ linearExtensions ω, q ^ linExtComaj ω T := by
  simp_rw [sum_monotoneThresholds_thetaWeight]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [pow_add]; ring

/-! ### Distribution $\mu_{\mathcal{L}}^q$ and expected down-degrees -/

/-- Compatibility of a set-valued linear extension $S \in \mathcal{L}^{+k}(P)$ with an order-ideal
multichain $\mathcal{I} = (I_1 \subseteq \dots \subseteq I_k)$. -/
def IsCompatibleWithMultichain {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (hcard : Fintype.card P = n) (S : SetValuedLinearExtension P k)
    (I : IdealMultichain P k) : Prop :=
  let X := SetValuedLinearExtension.tripleEquiv hcard k S
  ∀ j : Fin k, initialIdeal X.linExt (X.thresholds j) = I.ideals j

theorem isCompatibleWithMultichain_iff {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    {hcard : Fintype.card P = n} {S : SetValuedLinearExtension P k}
    {I : IdealMultichain P k} :
    IsCompatibleWithMultichain hcard S I ↔
      ∀ j : Fin k,
        initialIdeal (SetValuedLinearExtension.tripleEquiv hcard k S).linExt
          ((SetValuedLinearExtension.tripleEquiv hcard k S).thresholds j) = I.ideals j :=
  Iff.rfl

/-- Unnormalized weight of a multichain $\mathcal{I} \in \mathrm{IdealMultichain}\;P\;k$ summing
$\vartheta_\omega(T, \overline{t})$ over all linear extensions $T$ and weakly increasing thresholds
$0 \le t_1 \le \dots \le t_k \le n$ with $\mathrm{initialIdeal}\;T\;t_j = I_j$ (line 879). -/
noncomputable def muLinWeight {P R : Type*} [PartialOrder P] [Fintype P] [CommSemiring R]
    {n k : ℕ} (ω : P ≃ Fin n) (q : R) (I : IdealMultichain P k) : R := by
  classical
  exact ∑ T ∈ linearExtensions ω, ∑ t ∈ monotoneThresholds n k,
    if ∀ j : Fin k, initialIdeal T (t j).val = I.ideals j then thetaWeight ω q T t else 0

/-- The normalizing constant $\mathcal{Z}_{\mathcal{L}}(q) = q^{\binom{k}{2}} \qbinom{n + k}{n}_q
\sum_{T \in \mathcal{L}(P)} q^{\mathrm{comaj}_\omega(T)}$ (lines 831, 879, 885). -/
noncomputable def muLinNormConst {P R : Type*} [PartialOrder P] [CommSemiring R]
    {n : ℕ} (ω : P ≃ Fin n) (k : ℕ) (q : R) : R :=
  q ^ k.choose 2 * QAnalogue.qBinom q (n + k) n *
    ∑ T ∈ linearExtensions ω, q ^ linExtComaj ω T

theorem muLinNormConst_def {P R : Type*} [PartialOrder P] [CommSemiring R]
    {n : ℕ} (ω : P ≃ Fin n) (k : ℕ) (q : R) :
    muLinNormConst ω k q =
      q ^ k.choose 2 * QAnalogue.qBinom q (n + k) n *
        ∑ T ∈ linearExtensions ω, q ^ linExtComaj ω T :=
  (rfl)

/-- The $q$-distribution $\mu_{\mathcal{L}}^q(\mathcal{I}) =
\mathrm{muLinWeight}\;\omega\;q\;\mathcal{I} / \mathcal{Z}_{\mathcal{L}}(q)$ on order-ideal
multichains (lines 831, 879). -/
noncomputable def muLinQ {P K : Type*} [PartialOrder P] [Fintype P] [Field K]
    {n k : ℕ} (ω : P ≃ Fin n) (q : K) (I : IdealMultichain P k) : K :=
  muLinWeight ω q I / muLinNormConst ω k q

theorem muLinQ_def {P K : Type*} [PartialOrder P] [Fintype P] [Field K]
    {n k : ℕ} (ω : P ≃ Fin n) (q : K) (I : IdealMultichain P k) :
    muLinQ ω q I = muLinWeight ω q I / muLinNormConst ω k q := (rfl)

private lemma qBinom_add_symm {R : Type*} [CommSemiring R] (q : R) (n k : ℕ) :
    QAnalogue.qBinom q (n + k) n = QAnalogue.qBinom q (k + n) k := by
  have h := QAnalogue.qBinom_sub_self q (show k ≤ n + k by omega)
  rw [Nat.add_sub_cancel_right] at h; rw [h, Nat.add_comm]

/-- Summing `muLinWeight ω q I` over all multichains $\mathcal{I} \in
\mathrm{IdealMultichain}\;P\;k$ recovers `muLinNormConst ω k q`. -/
theorem sum_muLinWeight_eq_muLinNormConst {P R : Type*} [PartialOrder P] [Fintype P]
    [CommSemiring R] {n k : ℕ} (ω : P ≃ Fin n) (q : R) :
    (∑ I : IdealMultichain P k, muLinWeight ω q I) = muLinNormConst ω k q := by
  classical
  unfold muLinWeight; rw [Finset.sum_comm]
  have hswap : ∀ T ∈ linearExtensions ω,
      (∑ I : IdealMultichain P k, ∑ t ∈ monotoneThresholds n k,
        if ∀ j : Fin k, initialIdeal T (t j).val = I.ideals j then thetaWeight ω q T t else 0) =
        ∑ t ∈ monotoneThresholds n k, thetaWeight ω q T t := by
    intro T hT; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    let I₀ := IdealMultichain.ofLinExt T (mem_linearExtensions_iff.mp hT) (fun j ↦ (t j).val)
      (fun a b hab ↦ Fin.le_def.mp ((mem_monotoneThresholds_iff.mp ht) hab))
    rw [Finset.sum_eq_single I₀]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd (fun _ ↦ rfl) h
    · intro I _ hne
      exact ite_eq_right_iff.mpr fun hall ↦
        False.elim (hne (IdealMultichain.ext (funext fun j ↦ (hall j).symm)))
    · intro hnot; exact False.elim (hnot (Finset.mem_univ I₀))
  rw [Finset.sum_congr rfl hswap, sum_linearExtensions_thetaWeight, muLinNormConst_def,
    qBinom_add_symm]

/-- When $\mathcal{Z}_{\mathcal{L}}(q) \ne 0$, $\mu_{\mathcal{L}}^q$ sums to $1$ over all
order-ideal multichains. -/
theorem sum_muLinQ {P K : Type*} [PartialOrder P] [Fintype P] [Field K]
    {n k : ℕ} (ω : P ≃ Fin n) (q : K) (hZ : muLinNormConst ω k q ≠ 0) :
    (∑ I : IdealMultichain P k, muLinQ ω q I) = 1 := by
  simp_rw [muLinQ_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, sum_muLinWeight_eq_muLinNormConst, mul_inv_cancel₀ hZ]

/-- Repaired fiber relation for line 880: multiplying `muLinWeight ω q I` by the fiber multiplicity
$\prod_{j=1}^k \mathrm{ddeg}(I_j)$ gives the $q$-comajor sum over all $S \in \mathcal{L}^{+k}(P)$
compatible with $\mathcal{I}$. -/
theorem prod_downDegree_mul_muLinWeight_eq_sum_compat {P R : Type*} [PartialOrder P] [Fintype P]
    [CommSemiring R] {n k : ℕ} (ω : P ≃ Fin n) (q : R) (I : IdealMultichain P k) :
    let hcard : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
    (∏ j : Fin k, (downDegree (I.ideals j) : R)) * muLinWeight ω q I =
      ∑ S ∈ @Finset.filter (SetValuedLinearExtension P k)
          (fun S ↦ IsCompatibleWithMultichain hcard S I) (Classical.decPred _) Finset.univ,
        q ^ S.comaj (ω.trans (finCongr hcard.symm)) := by
  classical
  intro hcard
  rw [show @Finset.filter (SetValuedLinearExtension P k)
      (fun S ↦ IsCompatibleWithMultichain hcard S I) (Classical.decPred _) Finset.univ =
      Finset.univ.filter (fun S ↦ IsCompatibleWithMultichain hcard S I) by
    ext S; simp only [Finset.mem_filter]]
  by_cases hemp : ∃ j₀ : Fin k, I.ideals j₀ = ∅
  · rcases hemp with ⟨j₀, hj₀⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj₀, downDegree_empty, Nat.cast_zero]),
      zero_mul]
    symm; refine Finset.sum_eq_zero fun S hS ↦ False.elim ?_
    have hcomp := (Finset.mem_filter.mp hS).2 j₀
    let X := SetValuedLinearExtension.tripleEquiv hcard k S
    have hpos : 0 < (initialIdeal X.linExt (X.thresholds j₀)).card := by
      rw [card_initialIdeal X.linExt (X.thresholds_le j₀)]; exact X.thresholds_pos j₀
    rw [hcomp, hj₀, Finset.card_empty] at hpos; omega
  · have hpos_I : ∀ j : Fin k, 0 < (I.ideals j).card := fun j ↦
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun h ↦ hemp ⟨j, h⟩)
    let eT := SetValuedLinearExtension.tripleEquiv hcard k
    let compatSet := Finset.univ.filter fun X : SetValuedLinTriple P n k ↦
      ∀ j : Fin k, initialIdeal X.linExt (X.thresholds j) = I.ideals j
    have hrhs :
        (∑ S ∈ Finset.univ.filter (fun S : SetValuedLinearExtension P k ↦
            IsCompatibleWithMultichain hcard S I),
          q ^ S.comaj (ω.trans (finCongr hcard.symm))) =
        ∑ X ∈ compatSet, thetaWeight ω q X.linExt
            (fun j : Fin k ↦ ⟨X.thresholds j, Nat.lt_succ_of_le (X.thresholds_le j)⟩) := by
      refine Finset.sum_bij (fun S _ ↦ eT S)
        (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2⟩)
        (fun _ _ _ _ h ↦ eT.injective h) ?_ (fun S _ ↦ q_pow_comaj_eq_thetaWeight ω q S)
      intro X hX
      exact ⟨eT.symm X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [IsCompatibleWithMultichain]
        rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hX).2⟩, eT.right_inv X⟩
    rw [hrhs]; unfold muLinWeight; rw [Finset.mul_sum]; symm
    let proj : SetValuedLinTriple P n k → (Fin n ≃ P) × (Fin k → Fin (n + 1)) :=
      fun X ↦ (X.linExt, fun j ↦ ⟨X.thresholds j, Nat.lt_succ_of_le (X.thresholds_le j)⟩)
    have hbi : compatSet = (linearExtensions ω ×ˢ monotoneThresholds n k).biUnion
        (fun pt ↦ compatSet.filter (fun X ↦ proj X = pt)) := by
      ext X; simp only [Finset.mem_biUnion, Finset.mem_product, mem_linearExtensions_iff,
        mem_monotoneThresholds_iff, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨proj X, ⟨X.isLinearExtension,
          fun a b hab ↦ Fin.le_def.mpr (X.thresholds_mono hab)⟩, h, rfl⟩,
        by rintro ⟨_, -, h, -⟩; exact h⟩
    have hgroup :
        (∑ X ∈ compatSet, thetaWeight ω q X.linExt
            (fun j : Fin k ↦ ⟨X.thresholds j, Nat.lt_succ_of_le (X.thresholds_le j)⟩)) =
        ∑ pt ∈ linearExtensions ω ×ˢ monotoneThresholds n k,
          ∑ X ∈ compatSet.filter (fun X ↦ proj X = pt), thetaWeight ω q pt.1 pt.2 := by
      conv_lhs => rw [hbi]
      rw [Finset.sum_biUnion fun pt₁ _ pt₂ _ hne ↦ Finset.disjoint_left.mpr fun X h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)]
      refine Finset.sum_congr rfl fun pt _ ↦ Finset.sum_congr rfl fun X hX ↦ ?_
      rcases Prod.mk.inj (Finset.mem_filter.mp hX).2 with ⟨hl, ht'⟩; rw [← hl, ← ht']
    rw [hgroup, Finset.sum_product]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    by_cases hcompat : ∀ j : Fin k, initialIdeal T (t j).val = I.ideals j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcompat h]
      have ht_pos : ∀ j : Fin k, 0 < (t j).val := fun j ↦ by
        have hc := card_initialIdeal T (Nat.lt_succ_iff.mp (t j).isLt)
        rw [hcompat j] at hc; have := hpos_I j; omega
      let fib := compatSet.filter (fun X ↦ proj X = (T, t))
      have hmax_card : (Finset.univ.filter fun p : Fin k → P ↦
          ∀ j : Fin k, Maximal (fun x : P ↦ (T.symm x).val < (t j).val) (p j)).card =
          ∏ j : Fin k, downDegree (initialIdeal T (t j).val) := by
        rw [← card_maximal_tuples_eq_prod_downDegree T (fun j ↦ (t j).val)]
        congr 1; ext p; simp only [Finset.mem_filter]
      have hfib_card : fib.card = ∏ j : Fin k, downDegree (I.ideals j) := by
        rw [show (∏ j : Fin k, downDegree (I.ideals j)) =
            ∏ j : Fin k, downDegree (initialIdeal T (t j).val) from
            Finset.prod_congr rfl fun j _ ↦ by rw [hcompat j], ← hmax_card]
        refine Finset.card_bij (fun X _ ↦ X.cells) ?_ ?_ ?_
        · intro X hX
          rcases Prod.mk.inj (Finset.mem_filter.mp hX).2 with ⟨hlin, hthr⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩
          rw [← hlin, ← congrArg Fin.val (congrFun hthr j)]; exact X.cells_maximal j
        · intro X₁ hX₁ X₂ hX₂ hc_eq
          rcases Prod.mk.inj (Finset.mem_filter.mp hX₁).2 with ⟨hl1, ht1⟩
          rcases Prod.mk.inj (Finset.mem_filter.mp hX₂).2 with ⟨hl2, ht2⟩
          ext1
          · exact hl1.trans hl2.symm
          · funext j; exact congrArg Fin.val ((congrFun ht1 j).trans (congrFun ht2 j).symm)
          · exact hc_eq
        · intro p hp
          exact ⟨{ linExt := T, isLinearExtension := mem_linearExtensions_iff.mp hT,
                   thresholds := fun j ↦ (t j).val, thresholds_pos := ht_pos,
                   thresholds_le := fun j ↦ Nat.lt_succ_iff.mp (t j).isLt,
                   thresholds_mono := fun _ _ hab ↦
                     Fin.le_def.mp ((mem_monotoneThresholds_iff.mp ht) hab),
                   cells := p, cells_maximal := (Finset.mem_filter.mp hp).2 },
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcompat⟩,
              Prod.ext rfl (funext fun _ ↦ Fin.ext rfl)⟩, rfl⟩
      change ∑ _X ∈ fib, thetaWeight ω q T t = _
      rw [Finset.sum_const, hfib_card, nsmul_eq_mul, Nat.cast_prod]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcompat, mul_zero]
      refine Finset.sum_eq_zero fun X hX ↦ False.elim (hcompat fun j ↦ ?_)
      rcases Prod.mk.inj (Finset.mem_filter.mp hX).2 with ⟨hlin, hthr⟩
      rw [← hlin, ← congrArg Fin.val (congrFun hthr j)]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hX).1).2 j

private lemma muLinWeight_pos_rat {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (ω : P ≃ Fin n) {q : ℚ} (hq : 0 < q) (I : IdealMultichain P k)
    {T : Fin n ≃ P} (hT : T ∈ linearExtensions ω)
    {t : Fin k → Fin (n + 1)} (ht : t ∈ monotoneThresholds n k)
    (hcompat : ∀ j : Fin k, initialIdeal T (t j).val = I.ideals j) :
    0 < muLinWeight ω q I := by
  classical
  unfold muLinWeight
  have hnn : ∀ T' ∈ linearExtensions ω, (0 : ℚ) ≤ ∑ t' ∈ monotoneThresholds n k,
      if ∀ j : Fin k, initialIdeal T' (t' j).val = I.ideals j then thetaWeight ω q T' t' else 0 :=
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact (pow_pos hq _).le; exact le_rfl]
  refine lt_of_lt_of_le (lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun _ _ ↦ by split_ifs <;> [exact (pow_pos hq _).le; exact le_rfl]) ht))
    (Finset.single_le_sum hnn hT)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hcompat h]; exact pow_pos hq _

/-- Three-element lower set $\{(0, 0), (0, 1), (1, 0)\}$ of `Fin 2 × Fin 2` as a 1-step
`IdealMultichain`. -/
def diamondThreeElemMultichain : IdealMultichain (Fin 2 × Fin 2) 1 where
  ideals _ := {(0, 0), (0, 1), (1, 0)}
  isLowerSet _ := by
    intro a b hba ha
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp_all [Prod.le_def]
  mono := monotone_const

/-- Nonempty-ideal counterexample to unscaled line 880 on `Fin 2 × Fin 2` at $k = 1, q = 1$:
for $I_1 = \{(0, 0), (0, 1), (1, 0)\}$ ($\mathrm{ddeg}(I_1) = 2$), `muLinWeight` is positive while
multiplying by $\mathrm{ddeg}(I_1) = 2$ doubles it, disproving equality without the down-degree
product factor. -/
theorem muLinWeight_ne_sum_compat_diamond_nonempty :
    let hcard : Fintype.card (Fin 2 × Fin 2) = 4 :=
      (Fintype.card_congr Order.diamondRowLabeling).trans (Fintype.card_fin 4)
    muLinWeight Order.diamondRowLabeling (1 : ℚ) diamondThreeElemMultichain ≠
      ∑ S ∈ @Finset.filter (SetValuedLinearExtension (Fin 2 × Fin 2) 1)
          (fun S ↦ IsCompatibleWithMultichain hcard S diamondThreeElemMultichain)
          (Classical.decPred _) Finset.univ,
        (1 : ℚ) ^ S.comaj (Order.diamondRowLabeling.trans (finCongr hcard.symm)) := by
  intro hcard
  rw [← prod_downDegree_mul_muLinWeight_eq_sum_compat Order.diamondRowLabeling (1 : ℚ)
    diamondThreeElemMultichain]
  have hddeg : downDegree ({(0, 0), (0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) = 2 := by
    let _ : DecidableLT (Fin 2 × Fin 2) := instDecidableLTFinTwoProd
    rw [downDegree_def, show @Finset.filter (Fin 2 × Fin 2)
        (fun x ↦ ∀ y ∈ ({(0, 0), (0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)), ¬ x < y)
        (Classical.decPred _) {(0, 0), (0, 1), (1, 0)} =
        ({(0, 0), (0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)).filter
          (fun x ↦ ∀ y ∈ ({(0, 0), (0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)), ¬ x < y) by
      ext x; simp only [Finset.mem_filter]]; decide
  have hprod : (∏ j : Fin 1, (downDegree (diamondThreeElemMultichain.ideals j) : ℚ)) = 2 := by
    simp [diamondThreeElemMultichain, hddeg]
  have hpos : 0 < muLinWeight Order.diamondRowLabeling (1 : ℚ) diamondThreeElemMultichain := by
    refine muLinWeight_pos_rat Order.diamondRowLabeling zero_lt_one diamondThreeElemMultichain
      (mem_linearExtensions_iff.mpr isLinearExtension_diamondDescentTwoLinExt)
      ((mem_monotoneThresholds_iff (t := fun _ : Fin 1 ↦ (3 : Fin 5))).mpr monotone_const)
      fun _ ↦ ?_
    ext ⟨p1, p2⟩; rw [mem_initialIdeal_iff]
    change (diamondDescentTwoLinExt.symm (p1, p2)).val < 3 ↔
      (p1, p2) ∈ ({(0, 0), (0, 1), (1, 0)} : Finset (Fin 2 × Fin 2))
    fin_cases p1 <;> fin_cases p2 <;> decide
  rw [hprod]; linarith

/-- Exact semiring numerator identity for Theorem 21: summing
$(\prod_{j=1}^k \mathrm{ddeg}(I_j)) \cdot \mathrm{muLinWeight}\;\omega\;q\;\mathcal{I}$ over all
multichains $\mathcal{I}$ equals $\sum_{S \in \mathcal{L}^{+k}(P)} q^{\mathrm{comaj}^{+k}(S)}$. -/
theorem sum_prod_downDegree_mul_muLinWeight {P R : Type*} [PartialOrder P] [Fintype P]
    [CommSemiring R] {n k : ℕ} (ω : P ≃ Fin n) (q : R) :
    let hcard : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
    (∑ I : IdealMultichain P k,
        (∏ j : Fin k, (downDegree (I.ideals j) : R)) * muLinWeight ω q I) =
      ∑ S : SetValuedLinearExtension P k, q ^ S.comaj (ω.trans (finCongr hcard.symm)) := by
  classical
  intro hcard
  have hterm : ∀ I : IdealMultichain P k,
      (∏ j : Fin k, (downDegree (I.ideals j) : R)) * muLinWeight ω q I =
        ∑ S : SetValuedLinearExtension P k,
          if IsCompatibleWithMultichain hcard S I then
            q ^ S.comaj (ω.trans (finCongr hcard.symm))
          else 0 := fun I ↦ by
    rw [prod_downDegree_mul_muLinWeight_eq_sum_compat ω q I,
      show @Finset.filter (SetValuedLinearExtension P k)
        (fun S ↦ IsCompatibleWithMultichain hcard S I) (Classical.decPred _) Finset.univ =
        Finset.univ.filter (fun S ↦ IsCompatibleWithMultichain hcard S I) by
        ext S; simp only [Finset.mem_filter], ← Finset.sum_filter]
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  let X := SetValuedLinearExtension.tripleEquiv hcard k S
  let I₀ := IdealMultichain.ofLinExt X.linExt X.isLinearExtension X.thresholds X.thresholds_mono
  rw [Finset.sum_eq_single I₀]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd (fun _ ↦ rfl) h
  · intro I _ hne
    exact ite_eq_right_iff.mpr fun hc ↦
      False.elim (hne (IdealMultichain.ext (funext fun j ↦ (hc j).symm)))
  · intro hnot; exact False.elim (hnot (Finset.mem_univ I₀))

/-- Theorem 21 (`\label{thm:ExpectedComaj}`, Section 6, lines 883–896): over any field $K$, the
$\mu_{\mathcal{L}}^q$ expectation of $\prod_{j=1}^k \mathrm{ddeg}(I_j)$ equals
$\left(\sum_{S \in \mathcal{L}^{+k}(P)} q^{\mathrm{comaj}^{+k}(S)}\right) /
\mathcal{Z}_{\mathcal{L}}(q)$. -/
theorem expected_prod_downDegree_muLinQ {P K : Type*} [PartialOrder P] [Fintype P] [Field K]
    {n k : ℕ} (ω : P ≃ Fin n) (q : K) :
    let hcard : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
    (∑ I : IdealMultichain P k,
        (∏ j : Fin k, (downDegree (I.ideals j) : K)) * muLinQ ω q I) =
      (∑ S : SetValuedLinearExtension P k, q ^ S.comaj (ω.trans (finCongr hcard.symm))) /
        muLinNormConst ω k q := by
  intro hcard; simp_rw [muLinQ_def, div_eq_mul_inv, ← mul_assoc]
  rw [← Finset.sum_mul, sum_prod_downDegree_mul_muLinWeight, ← div_eq_mul_inv]

/-- For every finite poset $P$, labeling $\omega : P \simeq \mathrm{Fin}\,n$, $k \in \mathbb{N}$,
and real parameter $q > 0$, the normalizing constant $\mathcal{Z}_{\mathcal{L}}(q)$ is strictly
positive. -/
theorem muLinNormConst_pos_real {P : Type*} [PartialOrder P] {n : ℕ}
    (ω : P ≃ Fin n) (k : ℕ) {q : ℝ} (hq : 0 < q) : 0 < muLinNormConst ω k q := by
  let _ : Fintype P := Fintype.ofEquiv (Fin n) ω.symm
  rw [muLinNormConst_def, qBinom_add_symm, ← sum_monotoneThresholds_pow_eq_qBinom]
  have hcard : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
  obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension P
  have hT₀ : (finCongr hcard.symm).trans e ∈ linearExtensions ω := mem_linearExtensions_iff.mpr
    (Equiv.isLinearExtension_iff_strictMono_symm.mpr fun _ _ hxy ↦
      Fin.lt_def.mpr (Fin.lt_def.mp (he.symm_lt_of_lt hxy)))
  exact mul_pos
    (mul_pos (pow_pos hq _) (Finset.sum_pos (fun _ _ ↦ pow_pos hq _)
      ⟨fun _ ↦ 0, mem_monotoneThresholds_iff.mpr monotone_const⟩))
    (Finset.sum_pos (fun _ _ ↦ pow_pos hq _) ⟨(finCongr hcard.symm).trans e, hT₀⟩)

/-- For $q > 0$ in $\mathbb{R}$, $\mu_{\mathcal{L}}^q$ is a non-negative probability distribution
summing to $1$ on `IdealMultichain P k`. -/
theorem muLinQ_nonneg_and_sum_eq_one_real {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (ω : P ≃ Fin n) {q : ℝ} (hq : 0 < q) :
    (∀ I : IdealMultichain P k, 0 ≤ muLinQ ω q I) ∧
      (∑ I : IdealMultichain P k, muLinQ ω q I) = 1 := by
  have hZ := muLinNormConst_pos_real ω k hq
  refine ⟨fun I ↦ div_nonneg ?_ hZ.le, sum_muLinQ ω q hZ.ne'⟩
  unfold muLinWeight
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact (pow_pos hq _).le; exact le_rfl]

/-- Unconditional real specialization of Theorem 21 for $q > 0$,
with strictly positive denominator $\mathcal{Z}_{\mathcal{L}}(q) > 0$. -/
theorem expected_prod_downDegree_muLinQ_real {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (ω : P ≃ Fin n) {q : ℝ} (hq : 0 < q) :
    let hcard : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
    0 < muLinNormConst ω k q ∧
      (∑ I : IdealMultichain P k,
          (∏ j : Fin k, (downDegree (I.ideals j) : ℝ)) * muLinQ ω q I) =
        (∑ S : SetValuedLinearExtension P k, q ^ S.comaj (ω.trans (finCongr hcard.symm))) /
          muLinNormConst ω k q :=
  ⟨muLinNormConst_pos_real ω k hq, expected_prod_downDegree_muLinQ ω q⟩
end Papers.arxiv_2410_04860
