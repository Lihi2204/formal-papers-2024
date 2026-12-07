module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Fernandes, Alexei Vernitski, "Groups
   of permutations preserving orientation (parity) of subsets of a fixed size, and related
   monoids", arXiv:2402.05777v2, https://arxiv.org/abs/2402.05777v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05777.Inversions
public import Papers.arxiv_2402_05777.Oriented

/-!
# Generalized Subset-Parity Monoids $\Sigma_n^t$, Generating Sets, and Transversals

This module formalizes under standard Lean axioms the generalized subset-parity transformation
monoids $\Sigma_n^t$, their rank-filtered slices and boundary characterizations, the generating
sets of the classical transformation monoids $O_n, M_n, OP_n, OR_n$, and the injective-restriction
(transversal) characterizations from Sections 5–7 of Fernandes and Vernitski, *Groups of
permutations preserving orientation (parity) of subsets of a fixed size, and related monoids*
(`arXiv:2402.05777v2`).

## Main declarations

* `Papers.arxiv_2402_05777.mapRank`, `Papers.arxiv_2402_05777.setRankEq`,
  `Papers.arxiv_2402_05777.setRankLe`, `Papers.arxiv_2402_05777.setRankGe`: rank of a finite
  chain mapping and rank-filtered subsets $S(\mathbf{r} = k)$, $S(\mathbf{r} \le k)$,
  $S(\mathbf{r} \ge k)$.
* `Papers.arxiv_2402_05777.sigmaMonoid`, `Papers.arxiv_2402_05777.sigmaMonoid_one`,
  `Papers.arxiv_2402_05777.sigmaMonoid_self`,
  `Papers.arxiv_2402_05777.unitsSigmaMonoidMulEquiv`,
  `Papers.arxiv_2402_05777.sigmaMonoid_rankLe`: the monoids $\Sigma_n^t$ and their basic
  properties (Proposition `prop:monoids-easy-observations`).
* `Papers.arxiv_2402_05777.sigmaMonoid_two`,
  `Papers.arxiv_2402_05777.orderPreservingMonoid_eq_closure_rank_sub_one`,
  `Papers.arxiv_2402_05777.monotoneMonoid_eq_closure`,
  `Papers.arxiv_2402_05777.orientationPreservingMonoid_eq_closure`,
  `Papers.arxiv_2402_05777.orientedMonoid_eq_closure`: identification $\Sigma_n^2 = O_n$ and
  generators of $O_n, M_n, OP_n, OR_n$ (Propositions `t=2` and `prop:generators-of-monoids`).
* `Papers.arxiv_2402_05777.mem_orientationPreservingMonoid_iff_forall_inj_width_three`,
  `Papers.arxiv_2402_05777.mem_orientedMonoid_iff_forall_inj_width_four`,
  `Papers.arxiv_2402_05777.mem_monotoneMonoid_iff_forall_inj_width_four`,
  `Papers.arxiv_2402_05777.mem_orderPreservingMonoid_iff_forall_inj_width_two`,
  `Papers.arxiv_2402_05777.transversals`: width-3 and width-4 injective restriction
  characterizations (Proposition `w4` and Theorem `transversals`).

## Source correspondence

* Section 5 (lines 257–274): rank, $\Sigma_n^t$, rank-filtered subsets, and Proposition
  `prop:monoids-easy-observations`.
* Section 6 (lines 276–294): Proposition `t=2` ($\Sigma_n^2 = O_n$) and Proposition
  `prop:generators-of-monoids` (generators of $O_n, M_n, OP_n, OR_n$).
* Section 7 (lines 332, 349–422): width-3 characterization of $OP_n$, Proposition `w4`
  (width-4 characterization of $OR_n$), and Theorem `transversals`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05777

/-! ### Section 5: Rank, rank-filtered sets, and the monoids $\Sigma_n^t$ -/

/-- The rank of a mapping `f : Fin n → Fin m`, defined as the cardinality of its image. -/
def mapRank {n m : ℕ} (f : Fin n → Fin m) : ℕ := (Finset.univ.image f).card

/-- Unfolding lemma for `mapRank`. -/
theorem mapRank_def {n m : ℕ} (f : Fin n → Fin m) : mapRank f = (Finset.univ.image f).card := by
  rfl

/-- The rank of `f : Fin n → Fin m` is at most the domain size `n`. -/
theorem mapRank_le_left {n m : ℕ} (f : Fin n → Fin m) : mapRank f ≤ n :=
  Finset.card_image_le.trans_eq (Finset.card_fin n)

/-- The rank of `f : Fin n → Fin m` is at most the codomain size `m`. -/
theorem mapRank_le_right {n m : ℕ} (f : Fin n → Fin m) : mapRank f ≤ m :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- The rank of an endomorphism of `Fin n` is at most `n`. -/
theorem mapRank_le_card {n : ℕ} (f : Fin n → Fin n) : mapRank f ≤ n := mapRank_le_left f

/-- A mapping on a nonempty finite chain has positive rank. -/
theorem mapRank_pos {n m : ℕ} (hn : 0 < n) (f : Fin n → Fin m) : 0 < mapRank f :=
  Finset.card_pos.mpr ⟨f ⟨0, hn⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩

/-- The identity function on `Fin n` has rank `n`. -/
@[simp, grind =] theorem mapRank_id (n : ℕ) : mapRank (id : Fin n → Fin n) = n := by
  simp [mapRank_def]

/-- The identity transformation `1 : Function.End (Fin n)` has rank `n`. -/
@[simp, grind =] theorem mapRank_one (n : ℕ) : mapRank (1 : Function.End (Fin n)) = n :=
  mapRank_id n

/-- Every permutation of `Fin n` has rank `n`. -/
@[simp, grind =] theorem mapRank_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    mapRank (⇑σ : Fin n → Fin n) = n := by
  rw [mapRank_def, Finset.card_image_of_injective _ σ.injective, Finset.card_fin]

/-- A self-map of `Fin n` has full rank `n` if and only if it is bijective. -/
theorem mapRank_eq_self_iff_bijective {n : ℕ} (f : Fin n → Fin n) :
    mapRank f = n ↔ Function.Bijective f := by
  have h1 : (Finset.univ.image f).card = n ↔ Finset.univ.image f = Finset.univ := by
    simpa only [Fintype.card_fin] using Finset.card_eq_iff_eq_univ (s := Finset.univ.image f)
  rw [mapRank_def, h1, Finset.eq_univ_iff_forall]
  have hsurj : (∀ y : Fin n, y ∈ Finset.univ.image f) ↔ Function.Surjective f := by
    simp [Function.Surjective]
  rw [hsurj]; exact ⟨fun hs => ⟨Finite.injective_iff_surjective.mpr hs, hs⟩, fun hb => hb.2⟩

/-- Composition does not increase rank beyond the left factor. -/
theorem mapRank_comp_le_left {n k m : ℕ} (g : Fin k → Fin m) (f : Fin n → Fin k) :
    mapRank (g ∘ f) ≤ mapRank g :=
  Finset.card_le_card fun _ hy => let ⟨x, _, hx⟩ := Finset.mem_image.mp hy
    hx ▸ Finset.mem_image_of_mem g (Finset.mem_univ (f x))

/-- Composition does not increase rank beyond the right factor. -/
theorem mapRank_comp_le_right {n k m : ℕ} (g : Fin k → Fin m) (f : Fin n → Fin k) :
    mapRank (g ∘ f) ≤ mapRank f := by
  rw [mapRank_def, mapRank_def, ← Finset.image_image]; exact Finset.card_image_le

/-- Postcomposing by a permutation preserves rank. -/
@[simp, grind =] theorem mapRank_comp_perm_left {n m : ℕ} (σ : Equiv.Perm (Fin m))
    (f : Fin n → Fin m) : mapRank (⇑σ ∘ f) = mapRank f := by
  rw [mapRank_def, mapRank_def, ← Finset.image_image, Finset.card_image_of_injective _ σ.injective]

/-- Precomposing by a permutation preserves rank. -/
@[simp, grind =] theorem mapRank_comp_perm_right {n m : ℕ} (f : Fin n → Fin m)
    (σ : Equiv.Perm (Fin n)) : mapRank (f ∘ ⇑σ) = mapRank f := by
  rw [mapRank_def, mapRank_def]; congr 1; ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨x, hx⟩ => ⟨σ x, hx⟩, fun ⟨x, hx⟩ => ⟨σ.symm x, by simpa using hx⟩⟩

/-- Subset of `S` consisting of transformations of rank equal to `k`, denoted $S(\mathbf{r}=k)$. -/
def setRankEq {n : ℕ} (S : Set (Function.End (Fin n))) (k : ℕ) : Set (Function.End (Fin n)) :=
  {f ∈ S | mapRank f = k}

/-- Membership characterization for `setRankEq`. -/
@[simp, grind =] theorem mem_setRankEq_iff {n : ℕ} {S : Set (Function.End (Fin n))} {k : ℕ}
    {f : Function.End (Fin n)} : f ∈ setRankEq S k ↔ f ∈ S ∧ mapRank f = k := by rfl

/-- Subset of `S` consisting of transformations of rank at most `k`, denoted
$S(\mathbf{r} \le k)$. -/
def setRankLe {n : ℕ} (S : Set (Function.End (Fin n))) (k : ℕ) : Set (Function.End (Fin n)) :=
  {f ∈ S | mapRank f ≤ k}

/-- Membership characterization for `setRankLe`. -/
@[simp, grind =] theorem mem_setRankLe_iff {n : ℕ} {S : Set (Function.End (Fin n))} {k : ℕ}
    {f : Function.End (Fin n)} : f ∈ setRankLe S k ↔ f ∈ S ∧ mapRank f ≤ k := by rfl

/-- Subset of `S` consisting of transformations of rank at least `k`, denoted
$S(\mathbf{r} \ge k)$. -/
def setRankGe {n : ℕ} (S : Set (Function.End (Fin n))) (k : ℕ) : Set (Function.End (Fin n)) :=
  {f ∈ S | k ≤ mapRank f}

/-- Membership characterization for `setRankGe`. -/
@[simp, grind =] theorem mem_setRankGe_iff {n : ℕ} {S : Set (Function.End (Fin n))} {k : ℕ}
    {f : Function.End (Fin n)} : f ∈ setRankGe S k ↔ f ∈ S ∧ k ≤ mapRank f := by rfl

/-- The submonoid $\Sigma_n^t \le \mathrm{End}(\mathrm{Fin}\,n)$ of transformations whose
injective restrictions of width `t` are all even. -/
def sigmaMonoid (n t : ℕ) : Submonoid (Function.End (Fin n)) where
  carrier := {f : Function.End (Fin n) |
    ∀ S : Finset (Fin n), S.card = t → Set.InjOn f (S : Set (Fin n)) → Even (S.inversions f).card}
  one_mem' S _ _ := by change Even (S.inversions id).card; simp
  mul_mem' {g f} hg hf S hS hinj := by
    let g' : Fin n → Fin n := g; let f' : Fin n → Fin n := f
    change Set.InjOn (g' ∘ f') (S : Set (Fin n)) at hinj; change Even (S.inversions (g' ∘ f')).card
    have hf_inj : Set.InjOn f' (S : Set (Fin n)) := fun x hx y hy h => hinj hx hy (congrArg g' h)
    have hg_inj : Set.InjOn g' ((S.image f' : Finset (Fin n)) : Set (Fin n)) :=
      fun u hu v hv h => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
        exact congrArg f' (hinj hx hy h)
    have hdom : (PFun.res g' ((S.image f' : Finset (Fin n)) : Set (Fin n))).Dom =
        (PFun.res f' (S : Set (Fin n))).ran := by
      ext y; change (y ∈ (PFun.res g' _).Dom) ↔ ∃ x, y ∈ PFun.res f' (S : Set (Fin n)) x
      simp only [PFun.mem_dom, PFun.mem_res, Finset.mem_coe, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨x, hx, hfx⟩, _⟩ => ⟨x, hx, hfx⟩,
        fun ⟨x, hx, hfx⟩ => ⟨g' y, ⟨x, hx, hfx⟩, rfl⟩⟩
    have hcomp : (PFun.res g' ((S.image f' : Finset (Fin n)) : Set (Fin n))).comp
        (PFun.res f' (S : Set (Fin n))) = PFun.res (g' ∘ f') (S : Set (Fin n)) :=
      PFun.ext fun x z => by
        rw [PFun.comp_apply]
        change z ∈ (PFun.res f' (S : Set (Fin n)) x).bind
            (fun y => PFun.res g' ((S.image f' : Finset (Fin n)) : Set (Fin n)) y) ↔
          z ∈ PFun.res (g' ∘ f') (S : Set (Fin n)) x
        rw [Part.mem_bind_iff, PFun.mem_res]
        simp only [PFun.mem_res, Finset.mem_coe, Finset.mem_image, Function.comp_apply]
        exact ⟨fun ⟨_, ⟨hx, hfx⟩, _, hgy⟩ => ⟨hx, hfx ▸ hgy⟩,
          fun ⟨hx, hgfx⟩ => ⟨f' x, ⟨hx, rfl⟩, ⟨x, hx, rfl⟩, hgfx⟩⟩
    have hev := isEvenPartial_comp (isInjectivePartial_res_iff.mpr hf_inj)
      (isInjectivePartial_res_iff.mpr hg_inj) hdom (isEvenPartial_res_iff.mpr (hf S hS hf_inj))
      (isEvenPartial_res_iff.mpr (hg (S.image f') ((Finset.card_image_of_injOn hf_inj).trans hS)
        hg_inj))
    rwa [hcomp, isEvenPartial_res_iff] at hev

/-- Membership in `sigmaMonoid n t` via subset inversion counts. -/
@[simp, grind =] theorem mem_sigmaMonoid_iff {n t : ℕ} {f : Function.End (Fin n)} :
    f ∈ sigmaMonoid n t ↔
      ∀ S : Finset (Fin n), S.card = t → Set.InjOn f (S : Set (Fin n)) →
        Even (S.inversions f).card := by rfl

/-- Membership in `sigmaMonoid n t` expressed in terms of `IsInjectivePartial` and
`IsEvenPartial` on `PFun.res`. -/
theorem mem_sigmaMonoid_iff_isEvenPartial_res {n t : ℕ} {f : Function.End (Fin n)} :
    f ∈ sigmaMonoid n t ↔
      ∀ S : Finset (Fin n), S.card = t →
        IsInjectivePartial (PFun.res f (S : Set (Fin n))) →
          IsEvenPartial (PFun.res f (S : Set (Fin n))) := by
  let f' : Fin n → Fin n := f
  change f ∈ sigmaMonoid n t ↔ ∀ S : Finset (Fin n), S.card = t →
    IsInjectivePartial (PFun.res f' (S : Set (Fin n))) →
      IsEvenPartial (PFun.res f' (S : Set (Fin n)))
  rw [mem_sigmaMonoid_iff]; simp only [isInjectivePartial_res_iff, isEvenPartial_res_iff]; rfl

/-- At width `t = 1`, `sigmaMonoid n 1` equals the full transformation monoid `⊤`. -/
@[simp, grind =] theorem sigmaMonoid_one (n : ℕ) : sigmaMonoid n 1 = ⊤ := by
  ext f; let f' : Fin n → Fin n := f
  simp only [mem_sigmaMonoid_iff, Submonoid.mem_top, iff_true]; intro S hS _
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
  change Even (({a} : Finset (Fin n)).inversions f').card
  have hemp : ({a} : Finset (Fin n)).inversions f' = ∅ := by
    ext ⟨x, y⟩; simp only [Finset.mem_inversions, Finset.mem_singleton, Finset.notMem_empty,
      iff_false]; rintro ⟨rfl, rfl, hlt, -⟩; exact lt_irrefl _ hlt
  simp [hemp]

/-- At width `t = n`, `sigmaMonoid n n` consists of all transformations of rank at most `n - 1`
together with the alternating group $A_n$. -/
theorem sigmaMonoid_self (n : ℕ) :
    (sigmaMonoid n n : Set (Function.End (Fin n))) =
      setRankLe Set.univ (n - 1) ∪ {f | ∃ σ ∈ alternatingGroup (Fin n), f = ⇑σ} := by
  ext f; let f' : Fin n → Fin n := f
  simp only [SetLike.mem_coe, mem_sigmaMonoid_iff, Set.mem_union, mem_setRankLe_iff,
    Set.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · intro hf
    by_cases hfull : mapRank f' = n
    · right
      have hbij : Function.Bijective f' := (mapRank_eq_self_iff_bijective f').mp hfull
      refine ⟨Equiv.ofBijective f' hbij, ?_, rfl⟩
      rw [← isEvenPartial_coe_perm_iff, isEvenPartial_def, partialInversions_coe]
      exact hf Finset.univ (Finset.card_fin n) hbij.1.injOn
    · left; change mapRank f' ≤ n - 1; have := mapRank_le_card f'; omega
  · rintro (hrank | ⟨σ, hσ, rfl⟩)
    · intro S hS hinj
      change mapRank f' ≤ n - 1 at hrank; change Set.InjOn f' (S : Set (Fin n)) at hinj
      change Even (S.inversions f').card
      have hcard : S.card ≤ mapRank f' := by
        rw [← Finset.card_image_of_injOn hinj, mapRank_def]
        exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ S))
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain rfl : S = ∅ := Finset.eq_empty_of_isEmpty S; simp
      · omega
    · intro S hS _
      obtain rfl : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
      exact partialInversions_coe σ ▸ (isEvenPartial_def _).mp
        ((isEvenPartial_coe_perm_iff σ).mpr hσ)

/-- A permutation `σ` of `Fin n` belongs to `sigmaMonoid n t` if and only if
`σ ∈ gammaGroup n t`. -/
@[grind =] theorem perm_mem_sigmaMonoid_iff {n t : ℕ} (σ : Equiv.Perm (Fin n)) :
    (⇑σ : Function.End (Fin n)) ∈ sigmaMonoid n t ↔ σ ∈ gammaGroup n t := by
  let f : Function.End (Fin n) := ⇑σ
  change f ∈ sigmaMonoid n t ↔ σ ∈ gammaGroup n t
  rw [mem_sigmaMonoid_iff, mem_gammaGroup_iff]
  exact ⟨fun h S hS => h S hS σ.injective.injOn, fun h S hS _ => h S hS⟩

/-- Multiplicative equivalence identifying the group of units `(sigmaMonoid n t)ˣ` with
`gammaGroup n t`. -/
def unitsSigmaMonoidMulEquiv (n t : ℕ) : (sigmaMonoid n t)ˣ ≃* gammaGroup n t where
  toFun u :=
    ⟨{ toFun := u.1.1, invFun := (↑u⁻¹ : sigmaMonoid n t).1
       left_inv := congrFun (congrArg Subtype.val u.inv_val)
       right_inv := congrFun (congrArg Subtype.val u.val_inv) },
      (perm_mem_sigmaMonoid_iff _).mp u.1.2⟩
  invFun g :=
    { val := ⟨⇑g.1, (perm_mem_sigmaMonoid_iff g.1).mpr g.2⟩
      inv := ⟨⇑(g.1⁻¹), (perm_mem_sigmaMonoid_iff g.1⁻¹).mpr (inv_mem g.2)⟩
      val_inv := Subtype.ext (funext fun x => Equiv.apply_symm_apply g.1 x)
      inv_val := Subtype.ext (funext fun x => Equiv.symm_apply_apply g.1 x) }
  left_inv _ := Units.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (Equiv.ext fun _ => rfl)

/-- Evaluation of `unitsSigmaMonoidMulEquiv` on a unit `u : (sigmaMonoid n t)ˣ`. -/
@[simp, grind =] theorem unitsSigmaMonoidMulEquiv_apply {n t : ℕ}
    (u : (sigmaMonoid n t)ˣ) (x : Fin n) :
    ((unitsSigmaMonoidMulEquiv n t u : gammaGroup n t) : Equiv.Perm (Fin n)) x = u.1.1 x := by rfl

/-- Evaluation of `(unitsSigmaMonoidMulEquiv n t).symm` on `g : gammaGroup n t`. -/
@[simp, grind =] theorem unitsSigmaMonoidMulEquiv_symm_apply {n t : ℕ}
    (g : gammaGroup n t) (x : Fin n) :
    ((unitsSigmaMonoidMulEquiv n t).symm g).1.1 x = g.1 x := by rfl

/-- For `1 ≤ t`, every transformation of rank at most `t - 1` belongs to `sigmaMonoid n t`,
so $\Sigma_n^t(\mathbf{r} \le t - 1) = T_n(\mathbf{r} \le t - 1)$. -/
theorem sigmaMonoid_rankLe {n t : ℕ} (ht : 1 ≤ t) :
    setRankLe (sigmaMonoid n t : Set (Function.End (Fin n))) (t - 1) =
      setRankLe Set.univ (t - 1) := by
  ext f; let f' : Fin n → Fin n := f
  simp only [mem_setRankLe_iff, SetLike.mem_coe, Set.mem_univ, true_and, and_iff_right_iff_imp]
  intro hrank S hS hinj
  change mapRank f' ≤ t - 1 at hrank; change Set.InjOn f' (S : Set (Fin n)) at hinj
  have hcard : S.card ≤ mapRank f' := by
    rw [← Finset.card_image_of_injOn hinj, mapRank_def]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ S))
  omega

/-! ### Section 6: Identification $\Sigma_n^2 = O_n$ and generating sets -/

/-- At width `t = 2`, `sigmaMonoid n 2` coincides with `orderPreservingMonoid n`. -/
@[simp, grind =] theorem sigmaMonoid_two (n : ℕ) : sigmaMonoid n 2 = orderPreservingMonoid n := by
  ext f; let f' : Fin n → Fin n := f
  rw [mem_sigmaMonoid_iff, mem_orderPreservingMonoid_iff]
  change (∀ S : Finset (Fin n), S.card = 2 → Set.InjOn f' (S : Set (Fin n)) →
    Even (S.inversions f').card) ↔ Monotone f'
  constructor
  · intro hf x y hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    by_contra hgt; rw [not_le] at hgt
    have hinj : Set.InjOn f' ({x, y} : Finset (Fin n)) := fun a ha b hb hab => by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | rfl | exact absurd hab hgt.ne' | exact absurd hab hgt.ne
    have hev := hf {x, y} (Finset.card_pair hlt.ne) hinj
    have hinv : ({x, y} : Finset (Fin n)).inversions f' = {(x, y)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_inversions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | rfl, rfl | rfl, huv, -⟩
        · exact absurd huv (lt_irrefl _)
        · exact ⟨rfl, rfl⟩
        · exact absurd (hlt.trans huv) (lt_irrefl _)
        · exact absurd huv (lt_irrefl _)
      · rintro ⟨rfl, rfl⟩; exact ⟨Or.inl rfl, Or.inr rfl, hlt, hgt⟩
    rw [hinv, Finset.card_singleton] at hev; exact absurd hev (by decide)
  · intro hmono S _ _
    have hemp : S.inversions f' = ∅ := by
      ext ⟨u, v⟩; simp only [Finset.mem_inversions, Finset.notMem_empty, iff_false]
      rintro ⟨-, -, huv, hfv⟩; exact not_lt_of_ge (hmono huv.le) hfv
    simp [hemp]

private theorem exists_adj_eq_of_monotone_rank_lt {n : ℕ} {f : Fin n → Fin n} (hf : Monotone f)
    (hr : mapRank f < n) : ∃ a : ℕ, ∃ ha : a + 1 < n, f ⟨a, by omega⟩ = f ⟨a + 1, ha⟩ := by
  by_contra hno; push Not at hno
  have hstrict : StrictMono f := fun x y hxy => by
    have hstep : ∀ d : ℕ, (hd : x.1 + d + 1 < n) → f x < f ⟨x.1 + d + 1, hd⟩ := by
      intro d
      induction d with
      | zero =>
        intro hd
        simpa using lt_of_le_of_ne (hf (Fin.le_def.mpr (Nat.le_succ x.1))) (hno x.1 hd)
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans_le (hf (Fin.le_def.mpr (by dsimp; omega)))
    have hval : x.1 < y.1 := hxy
    have hfin : (⟨x.1 + (y.1 - x.1 - 1) + 1, by have := y.isLt; omega⟩ : Fin n) = y :=
      Fin.ext (by dsimp; omega)
    exact hfin ▸ hstep (y.1 - x.1 - 1) (by have := y.isLt; omega)
  have hfull : mapRank f = n := (mapRank_eq_self_iff_bijective f).mpr
    ⟨hstrict.injective, Finite.injective_iff_surjective.mp hstrict.injective⟩
  omega

private theorem exists_factor_monotone_of_lt {n : ℕ} {f : Fin n → Fin n} (hf : Monotone f)
    {a : ℕ} (ha : a + 1 < n) (heq : f ⟨a, by omega⟩ = f ⟨a + 1, ha⟩)
    {y : Fin n} (hy : y ∉ Finset.univ.image f) (hzy : f ⟨a, by omega⟩ < y) :
    ∃ g h : Fin n → Fin n, Monotone g ∧ Monotone h ∧ mapRank g = n - 1 ∧
      mapRank f < mapRank h ∧ g ∘ h = f := by
  let z : Fin n := f ⟨a, by omega⟩
  have hy_lt : y.1 < n := y.isLt; have hzy' : z.1 < y.1 := hzy
  have hfy : ∀ x : Fin n, f x ≠ y :=
    fun x h => hy (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
  let g : Fin n → Fin n := fun x =>
    if x.1 ≤ z.1 then x else if hxy : x.1 ≤ y.1 then ⟨x.1 - 1, by omega⟩ else x
  let h : Fin n → Fin n := fun x =>
    if x.1 ≤ a then f x else if hxy : (f x).1 < y.1 then ⟨(f x).1 + 1, by omega⟩ else f x
  have hg_mono : Monotone g := fun x₁ x₂ hle => by
    have : x₁.1 ≤ x₂.1 := hle; change (g x₁).1 ≤ (g x₂).1; dsimp only [g]
    split_ifs <;> (try dsimp only) <;> omega
  have hh_mono : Monotone h := fun x₁ x₂ hle => by
    have : x₁.1 ≤ x₂.1 := hle; have hfle : (f x₁).1 ≤ (f x₂).1 := hf hle
    have hne₂ : (f x₂).1 ≠ y.1 := fun he => hfy x₂ (Fin.ext he)
    change (h x₁).1 ≤ (h x₂).1; dsimp only [h]
    split_ifs with h1 h2 h3 h4 h5
    · exact hfle
    · have : (f x₁).1 ≤ z.1 := hf (Fin.le_def.mpr h1); dsimp only; omega
    · have : (f x₁).1 ≤ z.1 := hf (Fin.le_def.mpr h1); omega
    · omega
    · dsimp only; omega
    · dsimp only; omega
    · omega
    · omega
    · exact hfle
  have hg_img : Finset.univ.image g = Finset.univ.erase y := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    refine ⟨fun ⟨x, hx⟩ he => ?_, fun hne => ?_⟩
    · have hv := congrArg Fin.val (hx.trans he); dsimp only [g] at hv
      split_ifs at hv <;> (try dsimp only at hv) <;> omega
    · have hne' : v.1 ≠ y.1 := fun he => hne (Fin.ext he)
      by_cases hvz : v.1 ≤ z.1
      · exact ⟨v, by ext; dsimp only [g]; simp [hvz]⟩
      · by_cases hvy : v.1 < y.1
        · exact ⟨⟨v.1 + 1, by omega⟩, by ext; dsimp only [g]; split_ifs <;> dsimp only <;> omega⟩
        · exact ⟨v, by ext; dsimp only [g]; split_ifs <;> omega⟩
  have hcomp : g ∘ h = f := funext fun x => Fin.ext <| by
    simp only [Function.comp_apply]; have hne : (f x).1 ≠ y.1 := fun he => hfy x (Fin.ext he)
    dsimp only [h]; split_ifs with hxa hfy'
    · have hxz : (f x).1 ≤ z.1 := hf (Fin.le_def.mpr hxa); dsimp only [g]; simp [hxz]
    · have hzx : z.1 ≤ (f x).1 := Fin.le_def.mp (by
        simpa only [z, heq] using (hf (Fin.le_def.mpr (by dsimp; omega)) : f ⟨a + 1, ha⟩ ≤ f x))
      dsimp only [g]; split_ifs <;> dsimp only <;> omega
    · dsimp only [g]; split_ifs <;> omega
  have hh_rank : mapRank f < mapRank h := by
    have hz_mem : z ∈ Finset.univ.image h :=
      Finset.mem_image.mpr ⟨⟨a, by omega⟩, Finset.mem_univ _, by ext; dsimp only [h]; simp [z]⟩
    have hz1_mem : (⟨z.1 + 1, by omega⟩ : Fin n) ∈ (Finset.univ.image h).erase z := by
      refine Finset.mem_erase.mpr ⟨fun he => by have := congrArg Fin.val he; dsimp at this; omega,
        Finset.mem_image.mpr ⟨⟨a + 1, ha⟩, Finset.mem_univ _, ?_⟩⟩
      ext; dsimp only [h]; split_ifs with h1 h2
      · omega
      · simp [z, heq]
      · rw [← heq] at h2; exact absurd hzy' h2
    have hsub_img : Finset.univ.image f = ((Finset.univ.image h).erase z).image g := by
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨x, hx⟩ => ?_, fun ⟨w, hw, hgw⟩ => ?_⟩
      · by_cases hxz : h x = z
        · refine ⟨⟨z.1 + 1, by omega⟩, hz1_mem, ?_⟩
          have hgz1 : g ⟨z.1 + 1, by omega⟩ = z := by
            ext; dsimp only [g]; split_ifs <;> dsimp only <;> omega
          have hgx : g z = f x := hxz ▸ congrFun hcomp x
          have hgz : g z = z := by ext; dsimp only [g]; simp
          rw [hgz1, ← hgz, hgx, hx]
        · exact ⟨h x, Finset.mem_erase.mpr ⟨hxz, Finset.mem_image_of_mem h (Finset.mem_univ _)⟩,
            (congrFun hcomp x).trans hx⟩
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hw).2
        exact ⟨x, (congrFun hcomp x).symm.trans hgw⟩
    rw [mapRank_def, mapRank_def, hsub_img]
    exact Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem hz_mem)
  exact ⟨g, h, hg_mono, hh_mono, by rw [mapRank_def, hg_img, Finset.card_erase_of_mem
    (Finset.mem_univ y), Finset.card_fin], hh_rank, hcomp⟩

private theorem exists_factor_monotone {n : ℕ} {f : Fin n → Fin n} (hf : Monotone f)
    (hr : mapRank f < n) :
    ∃ g h : Fin n → Fin n, Monotone g ∧ Monotone h ∧ mapRank g = n - 1 ∧
      mapRank f < mapRank h ∧ g ∘ h = f := by
  obtain ⟨a, ha, heq⟩ := exists_adj_eq_of_monotone_rank_lt hf hr
  obtain ⟨y, hy⟩ : ∃ y : Fin n, y ∉ Finset.univ.image f := by
    by_contra hall; push Not at hall
    have : mapRank f = n := by rw [mapRank_def, Finset.eq_univ_iff_forall.mpr hall, Finset.card_fin]
    omega
  have hne_zy : f ⟨a, by omega⟩ ≠ y := fun h =>
    hy (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
  rcases lt_or_gt_of_ne hne_zy with hlt | hgt
  · exact exists_factor_monotone_of_lt hf ha heq hy hlt
  · let f' : Fin n → Fin n := ⇑(rhoPerm n) ∘ f ∘ ⇑(rhoPerm n)
    have hf' : Monotone f' :=
      (rhoPerm_strictAnti n).antitone.comp (hf.comp_antitone (rhoPerm_strictAnti n).antitone)
    let a' : ℕ := n - 2 - a; have ha' : a' + 1 < n := by omega
    have hr1 : rhoPerm n ⟨a', by omega⟩ = ⟨a + 1, ha⟩ := by ext; simp [a']; omega
    have hr2 : rhoPerm n ⟨a' + 1, ha'⟩ = ⟨a, by omega⟩ := by ext; simp [a']; omega
    have hy' : rhoPerm n y ∉ Finset.univ.image f' := fun hmem => by
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hmem
      have hx' := congrArg (rhoPerm n) hx
      simp only [f', Function.comp_apply, ← Equiv.Perm.mul_apply, rhoPerm_mul_self,
        Equiv.Perm.coe_one, id_eq] at hx'
      exact hy (Finset.mem_image.mpr ⟨rhoPerm n x, Finset.mem_univ _, hx'⟩)
    obtain ⟨g', h', hg', hh', hgr, hhr, hcomp'⟩ := exists_factor_monotone_of_lt hf' ha'
      (by simp only [f', Function.comp_apply, hr1, hr2, heq]) hy'
      (by simp only [f', Function.comp_apply, hr1, ← heq]; exact rhoPerm_strictAnti n hgt)
    refine ⟨⇑(rhoPerm n) ∘ g' ∘ ⇑(rhoPerm n), ⇑(rhoPerm n) ∘ h' ∘ ⇑(rhoPerm n),
      (rhoPerm_strictAnti n).antitone.comp (hg'.comp_antitone (rhoPerm_strictAnti n).antitone),
      (rhoPerm_strictAnti n).antitone.comp (hh'.comp_antitone (rhoPerm_strictAnti n).antitone),
      by simpa [mapRank_comp_perm_left, mapRank_comp_perm_right] using hgr,
      by have hrf' : mapRank f' = mapRank f := by
           simp [f', mapRank_comp_perm_left, mapRank_comp_perm_right]
         simpa [hrf', mapRank_comp_perm_left, mapRank_comp_perm_right] using hhr,
      funext fun x => ?_⟩
    simpa only [f', Function.comp_apply, ← Equiv.Perm.mul_apply, rhoPerm_mul_self,
      Equiv.Perm.coe_one, id_eq] using congrArg (rhoPerm n) (congrFun hcomp' (rhoPerm n x))

/-- The monoid $O_n$ is generated by its elements of rank `n - 1` together with the identity. -/
theorem orderPreservingMonoid_eq_closure_rank_sub_one (n : ℕ) :
    orderPreservingMonoid n =
      Submonoid.closure
        (setRankEq (orderPreservingMonoid n : Set (Function.End (Fin n))) (n - 1) ∪ {1}) := by
  let S : Set (Function.End (Fin n)) :=
    setRankEq (orderPreservingMonoid n : Set (Function.End (Fin n))) (n - 1) ∪ {1}
  apply le_antisymm
  · intro f hf
    have hind : ∀ k : ℕ, ∀ u : Function.End (Fin n), Monotone u → n - mapRank u ≤ k →
        u ∈ Submonoid.closure S := by
      intro k; induction k with
      | zero =>
        intro u hu hle
        have hfull : mapRank u = n := by have := mapRank_le_card u; omega
        let σ : Equiv.Perm (Fin n) :=
          Equiv.ofBijective u ((mapRank_eq_self_iff_bijective u).mp hfull)
        have hσ : σ = 1 := (perm_monotone_iff σ).mp hu
        have hu1 : u = 1 := funext fun x => congrArg (fun τ : Equiv.Perm (Fin n) => τ x) hσ
        rw [hu1]; exact Submonoid.subset_closure (Set.mem_union_right _ (Set.mem_singleton 1))
      | succ k ih =>
        intro u hu hle
        by_cases hfull : mapRank u = n
        · exact ih u hu (by omega)
        · obtain ⟨g, h, hg, hh, hgr, hhr, hcomp⟩ :=
            exists_factor_monotone hu (lt_of_le_of_ne (mapRank_le_card u) hfull)
          let g' : Function.End (Fin n) := g; let h' : Function.End (Fin n) := h
          have hfac : g' * h' = u := hcomp
          rw [← hfac]
          exact Submonoid.mul_mem _ (Submonoid.subset_closure
            (Set.mem_union_left _ ⟨mem_orderPreservingMonoid_iff.mpr hg, hgr⟩))
            (ih h' hh (by change n - mapRank h ≤ k; omega))
    exact hind (n - mapRank f) f (mem_orderPreservingMonoid_iff.mp hf) le_rfl
  · rw [Submonoid.closure_le]
    rintro f (⟨hf, -⟩ | h1)
    · exact hf
    · rw [Set.mem_singleton_iff.mp h1]; exact (orderPreservingMonoid n).one_mem

/-- The monoid $M_n$ is generated by $O_n \cup \{\rho_n\}$. -/
theorem monotoneMonoid_eq_closure (n : ℕ) :
    monotoneMonoid n =
      Submonoid.closure
        ((orderPreservingMonoid n : Set (Function.End (Fin n))) ∪
          {(⇑(rhoPerm n) : Function.End (Fin n))}) := by
  apply le_antisymm
  · intro f hf
    rcases mem_monotoneMonoid_iff.mp hf with hmono | hanti
    · exact Submonoid.subset_closure
        (Set.mem_union_left _ (mem_orderPreservingMonoid_iff.mpr hmono))
    · let r : Function.End (Fin n) := ⇑(rhoPerm n)
      let g : Function.End (Fin n) := ⇑(rhoPerm n) ∘ f
      have hg : g ∈ orderPreservingMonoid n :=
        mem_orderPreservingMonoid_iff.mpr ((rhoPerm_strictAnti n).antitone.comp hanti)
      have hfac : r * g = f := funext fun x => by
        change (rhoPerm n * rhoPerm n) (f x) = f x; rw [rhoPerm_mul_self]; rfl
      rw [← hfac]
      exact Submonoid.mul_mem _
        (Submonoid.subset_closure (Set.mem_union_right _ (Set.mem_singleton _)))
        (Submonoid.subset_closure (Set.mem_union_left _ hg))
  · rw [Submonoid.closure_le]
    rintro f (hf | hrho)
    · exact mem_monotoneMonoid_iff.mpr (Or.inl (mem_orderPreservingMonoid_iff.mp hf))
    · rw [Set.mem_singleton_iff.mp hrho]
      exact mem_monotoneMonoid_iff.mpr (Or.inr (rhoPerm_strictAnti n).antitone)

/-- The monoid $OP_n$ is generated by $O_n \cup Z_n$. -/
theorem orientationPreservingMonoid_eq_closure (n : ℕ) :
    orientationPreservingMonoid n =
      Submonoid.closure
        ((orderPreservingMonoid n : Set (Function.End (Fin n))) ∪
          ((fun σ : Equiv.Perm (Fin n) => (⇑σ : Function.End (Fin n))) ''
            (cyclicShiftGroup n : Set (Equiv.Perm (Fin n))))) := by
  apply le_antisymm
  · intro f hf
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hf1 : f = 1 := funext fun x => x.elim0
      rw [hf1]; exact Submonoid.one_mem _
    · obtain ⟨g, hg, hmono⟩ :=
        (mem_orientationPreservingMonoid_iff_exists_cyclicShiftGroup hn).mp hf
      let h : Function.End (Fin n) := f ∘ ⇑g
      let gi : Function.End (Fin n) := ⇑(g⁻¹)
      have hfac : h * gi = f := funext fun x => by change f ((g * g⁻¹) x) = f x; simp
      rw [← hfac]
      exact Submonoid.mul_mem _
        (Submonoid.subset_closure (Set.mem_union_left _ (mem_orderPreservingMonoid_iff.mpr hmono)))
        (Submonoid.subset_closure (Set.mem_union_right _ ⟨g⁻¹, inv_mem hg, rfl⟩))
  · rw [Submonoid.closure_le]
    rintro f (hf | ⟨σ, hσ, rfl⟩)
    · exact mem_orientationPreservingMonoid_iff.mpr
        (mem_orderPreservingMonoid_iff_isOrderPreservingPartial.mp
          hf).isOrientationPreservingPartial
    · exact (perm_mem_orientationPreservingMonoid_iff σ).mpr hσ

/-- The monoid $OR_n$ is generated by $O_n \cup D_n$. -/
theorem orientedMonoid_eq_closure (n : ℕ) :
    orientedMonoid n =
      Submonoid.closure
        ((orderPreservingMonoid n : Set (Function.End (Fin n))) ∪
          ((fun σ : Equiv.Perm (Fin n) => (⇑σ : Function.End (Fin n))) ''
            (dihedralPermGroup n : Set (Equiv.Perm (Fin n))))) := by
  let S : Set (Function.End (Fin n)) :=
    (orderPreservingMonoid n : Set (Function.End (Fin n))) ∪
      ((fun σ : Equiv.Perm (Fin n) => (⇑σ : Function.End (Fin n))) ''
        (dihedralPermGroup n : Set (Equiv.Perm (Fin n))))
  have hsubOP : orientationPreservingMonoid n ≤ Submonoid.closure S := by
    rw [orientationPreservingMonoid_eq_closure]
    exact Submonoid.closure_mono (Set.union_subset_union_right _
      (Set.image_mono (cyclicShiftGroup_le_dihedralPermGroup n)))
  apply le_antisymm
  · intro f hf
    rcases mem_orientedMonoid_iff_or_rhoPerm.mp hf with hOP | hOR
    · exact hsubOP hOP
    · let r : Function.End (Fin n) := ⇑(rhoPerm n)
      let g : Function.End (Fin n) := ⇑(rhoPerm n) ∘ f
      have hfac : r * g = f := funext fun x => by
        change (rhoPerm n * rhoPerm n) (f x) = f x; rw [rhoPerm_mul_self]; rfl
      rw [← hfac]
      exact Submonoid.mul_mem _ (Submonoid.subset_closure (Set.mem_union_right _
        ⟨rhoPerm n, rhoPerm_mem_dihedralPermGroup n, rfl⟩)) (hsubOP hOR)
  · rw [Submonoid.closure_le]
    rintro f (hf | ⟨σ, hσ, rfl⟩)
    · exact mem_orientedMonoid_iff_or_rhoPerm.mpr (Or.inl (mem_orientationPreservingMonoid_iff.mpr
        (mem_orderPreservingMonoid_iff_isOrderPreservingPartial.mp
          hf).isOrientationPreservingPartial))
    · rcases mem_dihedralPermGroup_iff.mp hσ with hZ | hZr
      · exact mem_orientedMonoid_iff_or_rhoPerm.mpr
          (Or.inl ((perm_mem_orientationPreservingMonoid_iff σ).mpr hZ))
      · refine mem_orientedMonoid_iff_or_rhoPerm.mpr (Or.inr ?_)
        change (⇑(rhoPerm n * σ) : Function.End (Fin n)) ∈ orientationPreservingMonoid n
        rw [perm_mem_orientationPreservingMonoid_iff]
        obtain ⟨k, hk⟩ := mem_cyclicShiftGroup_iff.mp hZr
        have hσ' : σ = sigmaPerm n ^ k * rhoPerm n := by
          simpa only [mul_assoc, rhoPerm_mul_self, mul_one] using congrArg (· * rhoPerm n) hk.symm
        rw [hσ', ← mul_assoc, rhoPerm_mul_sigmaPerm_zpow]
        simp only [mul_assoc, rhoPerm_mul_self, mul_one]
        exact mem_cyclicShiftGroup_iff.mpr ⟨-k, rfl⟩

/-- The monoid $O_n$ is generated by its elements of rank at least `n - 1`. -/
theorem orderPreservingMonoid_eq_closure_rankGe (n : ℕ) :
    orderPreservingMonoid n =
      Submonoid.closure
        (setRankGe (orderPreservingMonoid n : Set (Function.End (Fin n))) (n - 1)) := by
  apply le_antisymm
  · conv_lhs => rw [orderPreservingMonoid_eq_closure_rank_sub_one n]
    refine Submonoid.closure_mono ?_
    rintro f (⟨hf, hr⟩ | h1)
    · exact ⟨hf, hr.ge⟩
    · rw [Set.mem_singleton_iff.mp h1]; exact ⟨(orderPreservingMonoid n).one_mem, by simp⟩
  · exact Submonoid.closure_le.mpr fun _ hf => hf.1

private theorem submonoid_eq_closure_rankGe_of_closure {n : ℕ}
    (M : Submonoid (Function.End (Fin n))) (S : Set (Function.End (Fin n)))
    (hO : orderPreservingMonoid n ≤ M) (hS : ∀ f ∈ S, n - 1 ≤ mapRank f)
    (hM : M = Submonoid.closure ((orderPreservingMonoid n : Set (Function.End (Fin n))) ∪ S)) :
    M = Submonoid.closure (setRankGe (M : Set (Function.End (Fin n))) (n - 1)) := by
  apply le_antisymm
  · conv_lhs => rw [hM]
    rw [Submonoid.closure_le]
    rintro f (hf | hfS)
    · have hsub : setRankGe (orderPreservingMonoid n : Set (Function.End (Fin n))) (n - 1) ⊆
          setRankGe (M : Set (Function.End (Fin n))) (n - 1) := fun _ hg => ⟨hO hg.1, hg.2⟩
      exact Submonoid.closure_mono hsub ((orderPreservingMonoid_eq_closure_rankGe n).le hf)
    · have hmem : f ∈ M := hM ▸ Submonoid.subset_closure (Set.mem_union_right _ hfS)
      exact Submonoid.subset_closure ⟨hmem, hS f hfS⟩
  · exact Submonoid.closure_le.mpr fun _ hf => hf.1

/-- The monoid $M_n$ is generated by its elements of rank at least `n - 1`. -/
theorem monotoneMonoid_eq_closure_rankGe (n : ℕ) :
    monotoneMonoid n =
      Submonoid.closure (setRankGe (monotoneMonoid n : Set (Function.End (Fin n))) (n - 1)) :=
  submonoid_eq_closure_rankGe_of_closure (monotoneMonoid n) {(⇑(rhoPerm n) : Function.End (Fin n))}
    (fun _ hf => mem_monotoneMonoid_iff.mpr (Or.inl (mem_orderPreservingMonoid_iff.mp hf)))
    (fun _ hf => by rw [Set.mem_singleton_iff.mp hf]; simp)
    (monotoneMonoid_eq_closure n)

/-- The monoid $OP_n$ is generated by its elements of rank at least `n - 1`. -/
theorem orientationPreservingMonoid_eq_closure_rankGe (n : ℕ) :
    orientationPreservingMonoid n =
      Submonoid.closure
        (setRankGe (orientationPreservingMonoid n : Set (Function.End (Fin n))) (n - 1)) :=
  submonoid_eq_closure_rankGe_of_closure (orientationPreservingMonoid n)
    ((fun σ : Equiv.Perm (Fin n) => (⇑σ : Function.End (Fin n))) ''
      (cyclicShiftGroup n : Set (Equiv.Perm (Fin n))))
    (fun _ hf => mem_orientationPreservingMonoid_iff.mpr
      (mem_orderPreservingMonoid_iff_isOrderPreservingPartial.mp hf).isOrientationPreservingPartial)
    (by rintro _ ⟨σ, -, rfl⟩; simp)
    (orientationPreservingMonoid_eq_closure n)

/-- The monoid $OR_n$ is generated by its elements of rank at least `n - 1`. -/
theorem orientedMonoid_eq_closure_rankGe (n : ℕ) :
    orientedMonoid n =
      Submonoid.closure (setRankGe (orientedMonoid n : Set (Function.End (Fin n))) (n - 1)) :=
  submonoid_eq_closure_rankGe_of_closure (orientedMonoid n)
    ((fun σ : Equiv.Perm (Fin n) => (⇑σ : Function.End (Fin n))) ''
      (dihedralPermGroup n : Set (Equiv.Perm (Fin n))))
    (fun _ hf => mem_orientedMonoid_iff_or_rhoPerm.mpr (Or.inl
      (mem_orientationPreservingMonoid_iff.mpr
        (mem_orderPreservingMonoid_iff_isOrderPreservingPartial.mp
          hf).isOrientationPreservingPartial)))
    (by rintro _ ⟨σ, -, rfl⟩; simp)
    (orientedMonoid_eq_closure n)

/-! ### Section 7: Width-3 and width-4 characterizations and transversals -/

/-- Any sublist of a cyclic sequence is cyclic. -/
theorem IsCyclicSeq.sublist {n : ℕ} {l₁ l₂ : List (Fin n)} (hl₂ : IsCyclicSeq l₂)
    (hsub : List.Sublist l₁ l₂) : IsCyclicSeq l₁ := by
  rcases isCyclicSeq_iff_exists_rotate_sortedLE.mp hl₂ with rfl | ⟨i, hi, hsort⟩
  · rw [List.sublist_nil.mp hsub]; exact isCyclicSeq_nil
  · have hrot : l₂.rotate i = l₂.drop i ++ l₂.take i := List.rotate_eq_drop_append_take hi.le
    have hsplit : List.Sublist l₁ (l₂.take i ++ l₂.drop i) := by rwa [List.take_append_drop]
    obtain ⟨a, b, rfl, ha, hb⟩ := List.sublist_append_iff.mp hsplit
    have hsort' : (b ++ a).SortedLE :=
      List.sortedLE_iff_pairwise.mpr
        ((List.sortedLE_iff_pairwise.mp hsort).sublist (hrot ▸ hb.append ha))
    exact isCyclicSeq_rotate_iff.mp
      (List.rotate_append_length_eq a b ▸ sortedLE_implies_isCyclicSeq hsort')

/-- Any sublist of an anti-cyclic sequence is anti-cyclic. -/
theorem IsAntiCyclicSeq.sublist {n : ℕ} {l₁ l₂ : List (Fin n)} (hl₂ : IsAntiCyclicSeq l₂)
    (hsub : List.Sublist l₁ l₂) : IsAntiCyclicSeq l₁ :=
  isCyclicSeq_map_rhoPerm_iff.mp ((isCyclicSeq_map_rhoPerm_iff.mpr hl₂).sublist (hsub.map _))

/-- Any sublist of an oriented sequence is oriented. -/
theorem IsOrientedSeq.sublist {n : ℕ} {l₁ l₂ : List (Fin n)} (hl₂ : IsOrientedSeq l₂)
    (hsub : List.Sublist l₁ l₂) : IsOrientedSeq l₁ :=
  (isOrientedSeq_def _).mpr <|
    ((isOrientedSeq_def _).mp hl₂).elim (fun h => Or.inl (h.sublist hsub))
      (fun h => Or.inr (h.sublist hsub))

private theorem finset_sort_sublist_of_subset {n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T) :
    List.Sublist S.sort T.sort := by
  have hfilt : S.sort = T.sort.filter (fun x => decide (x ∈ S)) := by
    have hperm : S.sort.Perm (T.sort.filter (fun x => decide (x ∈ S))) :=
      (List.perm_ext_iff_of_nodup (Finset.sortedLT_sort S).nodup
        ((Finset.sortedLT_sort T).nodup.filter _)).mpr fun x => by
          simp only [Finset.mem_sort, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun hx => ⟨hST hx, hx⟩, fun h => h.2⟩
    exact hperm.eq_of_pairwise' (Finset.pairwise_sort S _) ((Finset.pairwise_sort T _).filter _)
  rw [hfilt]; exact List.filter_sublist

private theorem isCyclicSeq_res_of_subset {n : ℕ} {f : Fin n → Fin n} {S T : Finset (Fin n)}
    (hST : S ⊆ T) (hT : IsCyclicSeq (T.sort.map f)) : IsCyclicSeq (S.sort.map f) :=
  hT.sublist ((finset_sort_sublist_of_subset hST).map f)

private theorem isAntiCyclicSeq_res_of_subset {n : ℕ} {f : Fin n → Fin n} {S T : Finset (Fin n)}
    (hST : S ⊆ T) (hT : IsAntiCyclicSeq (T.sort.map f)) : IsAntiCyclicSeq (S.sort.map f) :=
  hT.sublist ((finset_sort_sublist_of_subset hST).map f)

private theorem isCyclicSeq_res_of_mem_OP {n : ℕ} {f : Function.End (Fin n)}
    (hf : f ∈ orientationPreservingMonoid n) (S : Finset (Fin n)) :
    IsCyclicSeq (S.sort.map (f : Fin n → Fin n)) := by
  let f' : Fin n → Fin n := f
  have huniv : IsCyclicSeq ((Finset.univ : Finset (Fin n)).sort.map f') := by
    rw [Fin.sort_univ, ← partialImageSeq_coe]
    exact (isOrientationPreservingPartial_def _).mp (mem_orientationPreservingMonoid_iff.mp hf)
  exact isCyclicSeq_res_of_subset (Finset.subset_univ S) huniv

private theorem isOrientedSeq_res_of_mem_OR {n : ℕ} {f : Function.End (Fin n)}
    (hf : f ∈ orientedMonoid n) (S : Finset (Fin n)) :
    IsOrientedSeq (S.sort.map (f : Fin n → Fin n)) := by
  let f' : Fin n → Fin n := f
  have huniv : IsOrientedSeq ((Finset.univ : Finset (Fin n)).sort.map f') := by
    rw [Fin.sort_univ, ← partialImageSeq_coe]
    exact (isOrientedPartial_def _).mp (mem_orientedMonoid_iff.mp hf)
  exact huniv.sublist ((finset_sort_sublist_of_subset (Finset.subset_univ S)).map f')

private theorem finset_sort_triple {n : ℕ} {x y z : Fin n} (hxy : x < y) (hyz : y < z) :
    ({x, y, z} : Finset (Fin n)).sort = [x, y, z] := by
  have hnodup : ([x, y, z] : List (Fin n)).Nodup := by simp [hxy.ne, hyz.ne, (hxy.trans hyz).ne]
  have hperm : ({x, y, z} : Finset (Fin n)).sort.Perm [x, y, z] :=
    (List.perm_ext_iff_of_nodup (Finset.sortedLT_sort _).nodup hnodup).mpr fun _ => by simp
  exact hperm.eq_of_pairwise' (Finset.pairwise_sort _ _)
    (by simp [hxy.le, hyz.le, (hxy.trans hyz).le])

private theorem cyclicDescentCount_triple {n : ℕ} (a b c : Fin n) :
    cyclicDescentCount [a, b, c] =
      (if b < a then 1 else 0) + (if c < b then 1 else 0) + (if a < c then 1 else 0) := by
  rw [cyclicDescentCount_def, Finset.card_filter]
  exact Fin.sum_univ_three (fun i : Fin 3 =>
    if ([a, b, c] : List (Fin n))[(i.1 + 1) % 3]'(Nat.mod_lt _ (by omega)) <
      ([a, b, c] : List (Fin n))[i.1] then (1 : ℕ) else 0)

private theorem cyclicAscentCount_triple {n : ℕ} (a b c : Fin n) :
    cyclicAscentCount [a, b, c] =
      (if a < b then 1 else 0) + (if b < c then 1 else 0) + (if c < a then 1 else 0) := by
  rw [cyclicAscentCount_def, Finset.card_filter]
  exact Fin.sum_univ_three (fun i : Fin 3 =>
    if ([a, b, c] : List (Fin n))[i.1] <
      ([a, b, c] : List (Fin n))[(i.1 + 1) % 3]'(Nat.mod_lt _ (by omega)) then (1 : ℕ) else 0)

private theorem isCyclicSeq_triple_iff_not_isAntiCyclicSeq {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    IsCyclicSeq [a, b, c] ↔ ¬ IsAntiCyclicSeq [a, b, c] := by
  rw [isCyclicSeq_def, isAntiCyclicSeq_def, cyclicDescentCount_triple, cyclicAscentCount_triple]
  have h1 : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  have h2 : b.1 ≠ c.1 := fun h => hbc (Fin.ext h)
  have h3 : a.1 ≠ c.1 := fun h => hac (Fin.ext h)
  simp only [Fin.lt_def]; split_ifs <;> omega

private theorem not_isCyclicSeq_triple_of_lt_lt {n : ℕ} {a b c : Fin n} :
    (a < c ∧ c < b) ∨ (b < a ∧ a < c) ∨ (c < b ∧ b < a) → ¬ IsCyclicSeq [a, b, c] := by
  rw [isCyclicSeq_def, cyclicDescentCount_triple]; simp only [Fin.lt_def]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> split_ifs <;> omega

private theorem not_both_isCyclicSeq_swap_triple {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ¬ (IsCyclicSeq [a, b, c] ∧ IsCyclicSeq [a, c, b]) := by
  rintro ⟨h1, h2⟩
  have hrev : ([a, b, c] : List (Fin n)).reverse = ([a, c, b] : List (Fin n)).rotate 1 := rfl
  exact (isCyclicSeq_triple_iff_not_isAntiCyclicSeq hab hbc hac).mp h1
    (isAntiCyclicSeq_iff_isCyclicSeq_reverse.mpr (hrev ▸ isCyclicSeq_rotate_iff.mpr h2))

private theorem isCyclicSeq_triple_of_inj_width_three {n : ℕ} {f : Fin n → Fin n}
    (h3 : ∀ S : Finset (Fin n), S.card = 3 → Set.InjOn f (S : Set (Fin n)) →
      IsCyclicSeq (S.sort.map f))
    {x y z : Fin n} (hxy : x < y) (hyz : y < z)
    (hfxy : f x ≠ f y) (hfyz : f y ≠ f z) (hfxz : f x ≠ f z) :
    IsCyclicSeq [f x, f y, f z] := by
  have hS : ({x, y, z} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy.ne, (hxy.trans hyz).ne]),
      Finset.card_pair hyz.ne]
  have hinj : Set.InjOn f (({x, y, z} : Finset (Fin n)) : Set (Fin n)) := fun u hu v hv huv => by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | rfl | exact absurd huv hfxy | exact absurd huv hfxz | exact absurd huv hfyz |
        exact absurd huv.symm hfxy | exact absurd huv.symm hfxz | exact absurd huv.symm hfyz
  simpa only [finset_sort_triple hxy hyz, List.map_cons, List.map_nil] using h3 {x, y, z} hS hinj

private theorem isCyclicSeq_sort_map_comp_sigmaPerm_pow {n : ℕ} (hn : 0 < n) (f : Fin n → Fin n)
    (k : ℕ) (S : Finset (Fin n)) :
    IsCyclicSeq (S.sort.map (f ∘ ⇑(sigmaPerm n ^ k))) ↔
      IsCyclicSeq ((S.image (sigmaPerm n ^ k)).sort.map f) := by
  let g := sigmaPerm n ^ k; let r := k % n; have hr_lt : r < n := Nat.mod_lt k hn
  have hval : ∀ x : Fin n, (g x : ℕ) = (x.1 + r) % n := fun x => by
    rw [val_sigmaPerm_pow hn, Nat.add_mod_mod]
  let A := S.sort.filter fun x => decide (x.1 + r < n)
  let B := S.sort.filter fun x => decide (¬ x.1 + r < n)
  have hltS : S.sort.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort S)
  have hndAB : (A ++ B).Nodup := List.nodup_append.mpr
    ⟨(Finset.sortedLT_sort S).nodup.filter _, (Finset.sortedLT_sort S).nodup.filter _,
      fun x hx1 y hx2 hxy => (of_decide_eq_true (List.mem_filter.mp hx2).2)
        (hxy ▸ of_decide_eq_true (List.mem_filter.mp hx1).2)⟩
  have hsplit : S.sort = A ++ B := by
    have hperm : S.sort.Perm (A ++ B) :=
      (List.perm_ext_iff_of_nodup (Finset.sortedLT_sort S).nodup hndAB).mpr fun x => by
        simp only [Finset.mem_sort, List.mem_append, A, B, List.mem_filter, decide_eq_true_eq]
        by_cases hxr : x.1 + r < n <;> simp [hxr]
    have hpw : (A ++ B).Pairwise (· ≤ ·) := List.pairwise_append.mpr
      ⟨(Finset.pairwise_sort S _).filter _, (Finset.pairwise_sort S _).filter _, fun a ha b hb => by
        have ha' : a.1 + r < n := of_decide_eq_true (List.mem_filter.mp ha).2
        have hb' : ¬ b.1 + r < n := of_decide_eq_true (List.mem_filter.mp hb).2
        exact Fin.le_def.mpr (by omega)⟩
    exact hperm.eq_of_pairwise' (Finset.pairwise_sort S _) hpw
  have himg_sort : (S.image g).sort = B.map g ++ A.map g := by
    have hnodup : (B.map g ++ A.map g).Nodup := by
      have hAB := List.nodup_append.mp hndAB
      refine List.nodup_append.mpr ⟨hAB.2.1.map g.injective, hAB.1.map g.injective,
        fun u hu v hv huv => ?_⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      exact hAB.2.2 a ha b hb (g.injective huv).symm
    have hperm : (S.image g).sort.Perm (B.map g ++ A.map g) :=
      (List.perm_ext_iff_of_nodup (Finset.sortedLT_sort _).nodup hnodup).mpr fun y => by
        simp only [Finset.mem_sort, Finset.mem_image, List.mem_append, List.mem_map, A, B,
          List.mem_filter, decide_eq_true_eq]
        refine ⟨fun ⟨x, hx, hgx⟩ => ?_, fun h => h.elim (fun ⟨x, hx, hgx⟩ => ⟨x, hx.1, hgx⟩)
          (fun ⟨x, hx, hgx⟩ => ⟨x, hx.1, hgx⟩)⟩
        by_cases hxr : x.1 + r < n
        · exact Or.inr ⟨x, ⟨hx, hxr⟩, hgx⟩
        · exact Or.inl ⟨x, ⟨hx, hxr⟩, hgx⟩
    have hpwB : (B.map g).Pairwise (· ≤ ·) := List.pairwise_map.mpr
      ((hltS.filter _).imp_of_mem fun {x y} hx hy hxy => by
        have hx' : ¬ x.1 + r < n := of_decide_eq_true (List.mem_filter.mp hx).2
        have hy' : ¬ y.1 + r < n := of_decide_eq_true (List.mem_filter.mp hy).2
        rw [Fin.le_def, hval x, hval y, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have : x.1 < y.1 := hxy; omega)
    have hpwA : (A.map g).Pairwise (· ≤ ·) := List.pairwise_map.mpr
      ((hltS.filter _).imp_of_mem fun {x y} hx hy hxy => by
        have hx' : x.1 + r < n := of_decide_eq_true (List.mem_filter.mp hx).2
        have hy' : y.1 + r < n := of_decide_eq_true (List.mem_filter.mp hy).2
        rw [Fin.le_def, hval x, hval y, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy']
        have : x.1 < y.1 := hxy; omega)
    have hpw : (B.map g ++ A.map g).Pairwise (· ≤ ·) := List.pairwise_append.mpr
      ⟨hpwB, hpwA, fun u hu v hv => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
        have hb' : ¬ b.1 + r < n := of_decide_eq_true (List.mem_filter.mp hb).2
        have ha' : a.1 + r < n := of_decide_eq_true (List.mem_filter.mp ha).2
        rw [Fin.le_def, hval b, hval a, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha']; omega⟩
    exact hperm.eq_of_pairwise' (Finset.pairwise_sort _ _) hpw
  have hrot : (S.sort.map (f ∘ g)).rotate A.length = (S.image g).sort.map f := by
    rw [hsplit, himg_sort, List.map_append, List.map_append, List.map_map, List.map_map]
    simpa [List.length_map] using List.rotate_append_length_eq (A.map (f ∘ g)) (B.map (f ∘ g))
  rw [← hrot, isCyclicSeq_rotate_iff]

/-- Width-3 injective restriction characterization of $OP_n$ for transformations of rank at least
`3`. -/
theorem mem_orientationPreservingMonoid_iff_forall_inj_width_three {n : ℕ}
    {f : Function.End (Fin n)} (hr : 3 ≤ mapRank f) :
    f ∈ orientationPreservingMonoid n ↔
      ∀ S : Finset (Fin n), S.card = 3 → Set.InjOn f (S : Set (Fin n)) →
        IsOrientationPreservingPartial (PFun.res f (S : Set (Fin n))) := by
  let f' : Fin n → Fin n := f
  refine ⟨fun hf S _ _ =>
      isOrientationPreservingPartial_res_iff.mpr (isCyclicSeq_res_of_mem_OP hf S),
    fun h3 => ?_⟩
  have h3' : ∀ S : Finset (Fin n), S.card = 3 → Set.InjOn f' (S : Set (Fin n)) →
      IsCyclicSeq (S.sort.map f') := fun S hS hinj =>
    isOrientationPreservingPartial_res_iff.mp (h3 S hS hinj)
  have hr' : 3 ≤ mapRank f' := hr
  have hn : 3 ≤ n := hr'.trans (mapRank_le_card f'); have hpos : 0 < n := by omega
  rw [mem_orientationPreservingMonoid_iff, isOrientationPreservingPartial_def]
  change IsCyclicSeq (partialImageSeq (f' : Fin n →. Fin n))
  rw [partialImageSeq_coe, isCyclicSeq_def]
  by_contra hgt; rw [not_le] at hgt
  have hcard2 : 1 < (Finset.univ.filter fun i : Fin ((List.finRange n).map f').length =>
      ((List.finRange n).map f')[(i.1 + 1) % ((List.finRange n).map f').length]'(Nat.mod_lt _ i.pos)
        < ((List.finRange n).map f')[i.1]).card := by rw [← cyclicDescentCount_def]; omega
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp hcard2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_map,
    List.length_finRange, List.getElem_map, List.getElem_finRange] at hp hq
  have hp_lt : p.1 < n := by simpa using p.isLt
  have hq_lt : q.1 < n := by simpa using q.isLt
  let k : ℕ := (p.1 + 1) % n; have hk_lt : k < n := Nat.mod_lt _ hpos
  let g : Fin n → Fin n := f' ∘ ⇑(sigmaPerm n ^ k)
  have hg3 : ∀ S : Finset (Fin n), S.card = 3 → Set.InjOn g (S : Set (Fin n)) →
      IsCyclicSeq (S.sort.map g) := fun S hS hinj => by
    rw [isCyclicSeq_sort_map_comp_sigmaPerm_pow hpos]
    refine h3' (S.image (sigmaPerm n ^ k))
      ((Finset.card_image_of_injective S (sigmaPerm n ^ k).injective).trans hS)
      fun u hu v hv h => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact congrArg (sigmaPerm n ^ k) (hinj hx hy h)
  have hgr : 3 ≤ mapRank g := by simpa [g] using hr'
  let j : ℕ := (q.1 + (n - k)) % n; have hj_lt : j < n := Nat.mod_lt _ hpos
  have hjk : (j + k) % n = q.1 := by
    dsimp only [j]; rw [Nat.mod_add_mod, show q.1 + (n - k) + k = q.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hq_lt]
  have hpk : (n - 1 + k) % n = p.1 := by
    dsimp only [k]; rw [Nat.add_mod_mod, show n - 1 + (p.1 + 1) = p.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hp_lt]
  have hj1 : j + 1 < n := by
    have : j ≠ n - 1 := fun h => hpq (Fin.ext (by rw [← hpk, ← h, hjk])); omega
  let x0 : Fin n := ⟨0, hpos⟩; let xj : Fin n := ⟨j, hj_lt⟩
  let xj1 : Fin n := ⟨j + 1, hj1⟩; let xL : Fin n := ⟨n - 1, by omega⟩
  have hg0 : g x0 < g xL := by
    have h1 : (sigmaPerm n ^ k) x0 = ⟨(p.1 + 1) % n, Nat.mod_lt _ hpos⟩ := by
      ext; rw [val_sigmaPerm_pow hpos]; simp [x0, k]
    have h2 : (sigmaPerm n ^ k) xL = ⟨p.1, hp_lt⟩ := by
      ext; rw [val_sigmaPerm_pow hpos]; exact hpk
    simp only [g, Function.comp_apply, h1, h2]; exact hp
  have hgj : g xj1 < g xj := by
    have h1 : (sigmaPerm n ^ k) xj = ⟨q.1, hq_lt⟩ := by
      ext; rw [val_sigmaPerm_pow hpos]; exact hjk
    have h2 : (sigmaPerm n ^ k) xj1 = ⟨(q.1 + 1) % n, Nat.mod_lt _ hpos⟩ := by
      ext; rw [val_sigmaPerm_pow hpos]; change (j + 1 + k) % n = (q.1 + 1) % n
      rw [show j + 1 + k = (j + k) + 1 by omega, ← Nat.mod_add_mod, hjk]
    simp only [g, Function.comp_apply, h1, h2]; exact hq
  have hj_lt_j1 : xj < xj1 := Fin.lt_def.mpr (Nat.lt_succ_self j)
  by_cases hab : g x0 = g xj
  · have hc_lt_d : g xj1 < g xL := hgj.trans (hab ▸ hg0)
    have hj1L : xj1 < xL := Fin.lt_def.mpr (by
      dsimp only [xj1, xL]
      have : j + 1 ≠ n - 1 := fun h => hc_lt_d.ne (congrArg g (Fin.ext h)); omega)
    exact not_isCyclicSeq_triple_of_lt_lt (Or.inr (Or.inl ⟨hgj, hab ▸ hg0⟩))
      (isCyclicSeq_triple_of_inj_width_three hg3 hj_lt_j1 hj1L hgj.ne' hc_lt_d.ne (hab ▸ hg0.ne))
  · have h0j : x0 < xj := Fin.lt_def.mpr (by
      dsimp only [x0, xj]
      have : j ≠ 0 := fun h => hab (congrArg g (Fin.ext h.symm)); omega)
    by_cases hac : g x0 = g xj1
    · have hj1L : xj1 < xL := Fin.lt_def.mpr (by
        dsimp only [xj1, xL]
        have : j + 1 ≠ n - 1 := fun h => hg0.ne (hac.trans (congrArg g (Fin.ext h))); omega)
      by_cases hbd : g xj = g xL
      · have hpos3 : 0 < (((Finset.univ.image g).erase (g x0)).erase (g xj)).card := by
          rw [mapRank_def] at hgr
          have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.image g) (a := g x0)
          have h2 := Finset.pred_card_le_card_erase
            (s := (Finset.univ.image g).erase (g x0)) (a := g xj)
          omega
        obtain ⟨e, he⟩ := Finset.card_pos.mp hpos3
        have he1 := Finset.mem_erase.mp he; have he2 := Finset.mem_erase.mp he1.2
        obtain ⟨m, -, hgm⟩ := Finset.mem_image.mp he2.2
        have hmj : m.1 ≠ j := fun h => he1.1 (hgm ▸ congrArg g (Fin.ext h))
        have hmj1 : m.1 ≠ j + 1 := fun h => he2.1 (hgm ▸ (congrArg g (Fin.ext h)).trans hac.symm)
        rcases (by omega : m.1 < j ∨ j + 1 < m.1) with hm_lt | hm_gt
        · have hc1 := isCyclicSeq_triple_of_inj_width_three hg3 (Fin.lt_def.mpr hm_lt) hj_lt_j1
            (hgm ▸ he1.1) hgj.ne' (hgm ▸ hac ▸ he2.1)
          have hc2 := isCyclicSeq_triple_of_inj_width_three hg3
            ((Fin.lt_def.mpr hm_lt).trans hj_lt_j1) hj1L
            (hgm ▸ hac ▸ he2.1) (hac ▸ hbd ▸ hab) (hgm ▸ hbd ▸ he1.1)
          rw [← hac] at hc1 hc2; rw [← hbd] at hc2
          exact not_both_isCyclicSeq_swap_triple (hgm ▸ he1.1) (Ne.symm hab) (hgm ▸ he2.1)
            ⟨hc1, hc2⟩
        · have hc1 := isCyclicSeq_triple_of_inj_width_three hg3 h0j
            (hj_lt_j1.trans (Fin.lt_def.mpr hm_gt)) hab (hgm ▸ he1.1.symm) (hgm ▸ he2.1.symm)
          have hc2 := isCyclicSeq_triple_of_inj_width_three hg3 hj_lt_j1 (Fin.lt_def.mpr hm_gt)
            hgj.ne' (hgm ▸ hac ▸ he2.1.symm) (hgm ▸ he1.1.symm)
          rw [← hac] at hc2
          exact not_both_isCyclicSeq_swap_triple (hgm ▸ he1.1) (Ne.symm hab) (hgm ▸ he2.1)
            ⟨isCyclicSeq_rotate_iff (k := 1).mp hc2, isCyclicSeq_rotate_iff (k := 1).mp hc1⟩
      · rcases lt_or_gt_of_ne hbd with hlt | hgt
        · exact not_isCyclicSeq_triple_of_lt_lt (Or.inr (Or.inl ⟨hgj, hlt⟩))
            (isCyclicSeq_triple_of_inj_width_three hg3 hj_lt_j1 hj1L hgj.ne' (hac ▸ hg0.ne) hbd)
        · exact not_isCyclicSeq_triple_of_lt_lt (Or.inl ⟨hg0, hgt⟩)
            (isCyclicSeq_triple_of_inj_width_three hg3 h0j (hj_lt_j1.trans hj1L) hab hbd hg0.ne)
    · have hc_abc := isCyclicSeq_triple_of_inj_width_three hg3 h0j hj_lt_j1 hab hgj.ne' hac
      have hc_lt_a : g xj1 < g x0 := (lt_or_gt_of_ne hac).resolve_left fun hlt =>
        (lt_or_gt_of_ne hab).elim
          (fun _ => not_isCyclicSeq_triple_of_lt_lt (Or.inl ⟨hlt, hgj⟩) hc_abc)
          (fun h2 => not_isCyclicSeq_triple_of_lt_lt (Or.inr (Or.inl ⟨h2, hlt⟩)) hc_abc)
      have hj1L : xj1 < xL := Fin.lt_def.mpr (by
        dsimp only [xj1, xL]
        have : j + 1 ≠ n - 1 := fun h => (hc_lt_a.trans hg0).ne (congrArg g (Fin.ext h)); omega)
      by_cases hbd : g xj = g xL
      · exact not_isCyclicSeq_triple_of_lt_lt (Or.inr (Or.inl ⟨hc_lt_a, hg0⟩))
          (isCyclicSeq_triple_of_inj_width_three hg3 (h0j.trans hj_lt_j1) hj1L
            hac (hbd ▸ hgj.ne) hg0.ne)
      · rcases lt_or_gt_of_ne hbd with hlt | hgt
        · exact not_isCyclicSeq_triple_of_lt_lt (Or.inr (Or.inl ⟨hgj, hlt⟩))
            (isCyclicSeq_triple_of_inj_width_three hg3 hj_lt_j1 hj1L hgj.ne'
              (hc_lt_a.trans hg0).ne hbd)
        · exact not_isCyclicSeq_triple_of_lt_lt (Or.inl ⟨hg0, hgt⟩)
            (isCyclicSeq_triple_of_inj_width_three hg3 h0j (hj_lt_j1.trans hj1L) hab hbd hg0.ne)

/-- Non-injective width-3 characterization of $OP_n$ for transformations of rank at least `3`. -/
theorem mem_orientationPreservingMonoid_iff_forall_width_three {n : ℕ}
    {f : Function.End (Fin n)} (hr : 3 ≤ mapRank f) :
    f ∈ orientationPreservingMonoid n ↔
      ∀ S : Finset (Fin n), S.card = 3 →
        IsOrientationPreservingPartial (PFun.res f (S : Set (Fin n))) :=
  ⟨fun hf S _ => isOrientationPreservingPartial_res_iff.mpr (isCyclicSeq_res_of_mem_OP hf S),
    fun h => (mem_orientationPreservingMonoid_iff_forall_inj_width_three hr).mpr
      fun S hS _ => h S hS⟩

private theorem isCyclicSeq_iff_not_isAntiCyclicSeq_of_card_three {n : ℕ} {f : Fin n → Fin n}
    {T : Finset (Fin n)} (hT : T.card = 3) (hinj : Set.InjOn f (T : Set (Fin n))) :
    IsCyclicSeq (T.sort.map f) ↔ ¬ IsAntiCyclicSeq (T.sort.map f) := by
  have hlen : T.sort.length = 3 := (Finset.length_sort _).trans hT
  match hsort : T.sort with
  | [x, y, z] =>
    have hnd : ([x, y, z] : List (Fin n)).Nodup := hsort ▸ (Finset.sortedLT_sort T).nodup
    have hx : x ∈ T := (Finset.mem_sort _).mp (hsort ▸ List.mem_cons_self)
    have hy : y ∈ T := (Finset.mem_sort _).mp (hsort ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hz : z ∈ T := (Finset.mem_sort _).mp
      (hsort ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rw [hsort]; simp only [List.map_cons, List.map_nil]
    exact isCyclicSeq_triple_iff_not_isAntiCyclicSeq (fun h => hnd.1.1 (hinj hx hy h))
      (fun h => hnd.2.1 (hinj hy hz h)) (fun h => hnd.1.2 (hinj hx hz h))
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [hsort] at hlen

private theorem isCyclicSeq_insert_iff_of_forall_inj_width_four {n : ℕ} {f : Fin n → Fin n}
    (hr : 4 ≤ mapRank f)
    (h4 : ∀ U : Finset (Fin n), U.card = 4 → Set.InjOn f (U : Set (Fin n)) →
      IsOrientedSeq (U.sort.map f))
    {P : Finset (Fin n)} (hP : P.card = 2) (hPinj : Set.InjOn f (P : Set (Fin n)))
    {x y : Fin n} (hx : f x ∉ P.image f) (hy : f y ∉ P.image f) :
    IsCyclicSeq ((insert x P).sort.map f) ↔ IsCyclicSeq ((insert y P).sort.map f) := by
  have h1step : ∀ u v : Fin n, f u ∉ P.image f → f v ∉ P.image f → f u ≠ f v →
      (IsCyclicSeq ((insert u P).sort.map f) ↔ IsCyclicSeq ((insert v P).sort.map f)) := by
    intro u v hu hv huv
    have huP : u ∉ P := fun h => hu (Finset.mem_image_of_mem f h)
    have hvP : v ∉ P := fun h => hv (Finset.mem_image_of_mem f h)
    have huv' : u ≠ v := fun h => huv (congrArg f h)
    let U : Finset (Fin n) := insert u (insert v P)
    have hUcard : U.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huv', huP]), Finset.card_insert_of_notMem hvP, hP]
    have hUinj : Set.InjOn f (U : Set (Fin n)) := fun a ha b hb hab => by
      simp only [U, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      · rfl
      · exact absurd hab huv
      · exact absurd (hab ▸ Finset.mem_image_of_mem f hb) hu
      · exact absurd hab.symm huv
      · rfl
      · exact absurd (hab ▸ Finset.mem_image_of_mem f hb) hv
      · exact absurd (hab.symm ▸ Finset.mem_image_of_mem f ha) hu
      · exact absurd (hab.symm ▸ Finset.mem_image_of_mem f ha) hv
      · exact hPinj ha hb hab
    have h1U : insert u P ⊆ U := Finset.insert_subset_insert u (Finset.subset_insert v P)
    have h2U : insert v P ⊆ U := Finset.subset_insert u (insert v P)
    rcases (isOrientedSeq_def _).mp (h4 U hUcard hUinj) with hcyc | hanti
    · exact iff_of_true (isCyclicSeq_res_of_subset h1U hcyc) (isCyclicSeq_res_of_subset h2U hcyc)
    · exact iff_of_false
        ((isCyclicSeq_iff_not_isAntiCyclicSeq_of_card_three
          (by rw [Finset.card_insert_of_notMem huP, hP])
          (hUinj.mono (Finset.coe_subset.mpr h1U))).not.mpr
          (not_not.mpr (isAntiCyclicSeq_res_of_subset h1U hanti)))
        ((isCyclicSeq_iff_not_isAntiCyclicSeq_of_card_three
          (by rw [Finset.card_insert_of_notMem hvP, hP])
          (hUinj.mono (Finset.coe_subset.mpr h2U))).not.mpr
          (not_not.mpr (isAntiCyclicSeq_res_of_subset h2U hanti)))
  by_cases hxy : f x = f y
  · have hcard3 : ((insert x P).image f).card = 3 := by
      rw [Finset.image_insert, Finset.card_insert_of_notMem hx,
        Finset.card_image_of_injOn hPinj, hP]
    have hne : (Finset.univ.image f \ (insert x P).image f).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)).trans_eq hcard3
      rw [← mapRank_def] at this; omega
    obtain ⟨_, hval⟩ := hne; obtain ⟨himg, hnot⟩ := Finset.mem_sdiff.mp hval
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp himg
    have hwx : f w ≠ f x := fun h =>
      hnot (h ▸ Finset.mem_image_of_mem f (Finset.mem_insert_self x P))
    have hwP : f w ∉ P.image f := fun h =>
      hnot (Finset.image_subset_image (Finset.subset_insert x P) h)
    exact (h1step x w hx hwP hwx.symm).trans (h1step w y hwP hy (hxy ▸ hwx))
  · exact h1step x y hx hy hxy

private theorem isCyclicSeq_eq_of_forall_inj_width_four {n : ℕ} {f : Fin n → Fin n}
    (hr : 4 ≤ mapRank f)
    (h4 : ∀ U : Finset (Fin n), U.card = 4 → Set.InjOn f (U : Set (Fin n)) →
      IsOrientedSeq (U.sort.map f))
    {T₁ T₂ : Finset (Fin n)} (hT₁ : T₁.card = 3) (hT₂ : T₂.card = 3)
    (hinj₁ : Set.InjOn f (T₁ : Set (Fin n))) (hinj₂ : Set.InjOn f (T₂ : Set (Fin n))) :
    IsCyclicSeq (T₁.sort.map f) ↔ IsCyclicSeq (T₂.sort.map f) := by
  have hind : ∀ k : ℕ, ∀ T₁ : Finset (Fin n), T₁.card = 3 → Set.InjOn f (T₁ : Set (Fin n)) →
      (T₁ \ T₂).card = k → (IsCyclicSeq (T₁.sort.map f) ↔ IsCyclicSeq (T₂.sort.map f)) := by
    intro k; induction k with
    | zero =>
      intro T₁ hT₁ _ h0
      rw [Finset.eq_of_subset_of_card_le
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)) (by omega)]
    | succ k ih =>
      intro T₁ hT₁ hinj₁ hcard
      have hcard21 : (T₂ \ T₁).card = k + 1 := by
        have h1 := Finset.card_sdiff_add_card_inter T₁ T₂
        have h2 := Finset.card_sdiff_add_card_inter T₂ T₁
        rw [Finset.inter_comm] at h2; omega
      have hstep : ∃ x ∈ T₁ \ T₂, ∃ y ∈ T₂ \ T₁, f y ∉ (T₁.erase x).image f := by
        by_cases hex : ∃ y ∈ T₂ \ T₁, f y ∈ T₁.image f
        · obtain ⟨y, hy, hfy⟩ := hex; obtain ⟨x, hxT₁, hfx⟩ := Finset.mem_image.mp hfy
          have hx_not : x ∉ T₂ := fun hxT₂ =>
            (Finset.mem_sdiff.mp hy).2 (hinj₂ hxT₂ (Finset.mem_sdiff.mp hy).1 hfx ▸ hxT₁)
          refine ⟨x, Finset.mem_sdiff.mpr ⟨hxT₁, hx_not⟩, y, hy, fun hmem => ?_⟩
          obtain ⟨z, hz, hfz⟩ := Finset.mem_image.mp hmem
          exact (Finset.mem_erase.mp hz).1
            (hinj₁ (Finset.mem_erase.mp hz).2 hxT₁ (hfz.trans hfx.symm))
        · push Not at hex
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (T₁ \ T₂).card)
          obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (T₂ \ T₁).card)
          exact ⟨x, hx, y, hy, fun hmem =>
            hex y hy (Finset.image_subset_image (Finset.erase_subset x T₁) hmem)⟩
      obtain ⟨x, hx, y, hy, hfyP⟩ := hstep
      have hxT₁ : x ∈ T₁ := (Finset.mem_sdiff.mp hx).1
      let P : Finset (Fin n) := T₁.erase x
      have hPinj : Set.InjOn f (P : Set (Fin n)) :=
        hinj₁.mono (Finset.coe_subset.mpr (Finset.erase_subset x T₁))
      have hfxP : f x ∉ P.image f := fun hmem => by
        obtain ⟨z, hz, hfz⟩ := Finset.mem_image.mp hmem
        exact (Finset.mem_erase.mp hz).1 (hinj₁ (Finset.mem_erase.mp hz).2 hxT₁ hfz)
      let T₁' : Finset (Fin n) := insert y P
      have hT₁'_inj : Set.InjOn f (T₁' : Set (Fin n)) := fun a ha b hb hab => by
        simp only [T₁', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · rfl
        · exact absurd (hab ▸ Finset.mem_image_of_mem f hb) hfyP
        · exact absurd (hab.symm ▸ Finset.mem_image_of_mem f ha) hfyP
        · exact hPinj ha hb hab
      have hsdiff_eq : T₁' \ T₂ = (T₁ \ T₂).erase x := by
        ext z; simp only [T₁', P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        refine ⟨fun ⟨h1, hz2⟩ => h1.elim (fun h => absurd (h ▸ (Finset.mem_sdiff.mp hy).1) hz2)
          (fun ⟨h1, h2⟩ => ⟨h1, h2, hz2⟩), fun ⟨h1, h2, h3⟩ => ⟨Or.inr ⟨h1, h2⟩, h3⟩⟩
      have hiff := isCyclicSeq_insert_iff_of_forall_inj_width_four hr h4
        (by rw [Finset.card_erase_of_mem hxT₁, hT₁]) hPinj hfxP hfyP
      rw [Finset.insert_erase hxT₁] at hiff
      exact hiff.trans (ih T₁'
        (by rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.mp hy).2
          (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hxT₁, hT₁])
        hT₁'_inj (by rw [hsdiff_eq, Finset.card_erase_of_mem hx, hcard]; rfl))
  exact hind (T₁ \ T₂).card T₁ hT₁ hinj₁ rfl

/-- Width-4 injective restriction characterization of $OR_n$ for transformations of rank at least
`4`. -/
theorem mem_orientedMonoid_iff_forall_inj_width_four {n : ℕ} {f : Function.End (Fin n)}
    (hr : 4 ≤ mapRank f) :
    f ∈ orientedMonoid n ↔
      ∀ S : Finset (Fin n), S.card = 4 → Set.InjOn f (S : Set (Fin n)) →
        IsOrientedPartial (PFun.res f (S : Set (Fin n))) := by
  let f' : Fin n → Fin n := f
  refine ⟨fun hf S _ _ => isOrientedPartial_res_iff.mpr (isOrientedSeq_res_of_mem_OR hf S),
    fun h4 => ?_⟩
  have h4' : ∀ U : Finset (Fin n), U.card = 4 → Set.InjOn f' (U : Set (Fin n)) →
      IsOrientedSeq (U.sort.map f') := fun U hU hinj => isOrientedPartial_res_iff.mp (h4 U hU hinj)
  have hr' : 4 ≤ mapRank f' := hr
  obtain ⟨V, hVsub, hVcard⟩ := Finset.exists_subset_card_eq
    (by rw [← mapRank_def]; omega : 3 ≤ (Finset.univ.image f').card)
  have hpre : ∀ v ∈ V, ∃ x : Fin n, f' x = v := fun v hv =>
    let ⟨x, _, hx⟩ := Finset.mem_image.mp (hVsub hv); ⟨x, hx⟩
  classical
  let pick : Fin n → Fin n := fun v => if hv : v ∈ V then (hpre v hv).choose
    else ⟨0, by have := mapRank_le_card f'; omega⟩
  have hfpick : ∀ v ∈ V, f' (pick v) = v := fun v hv => by
    simp only [pick, hv, ↓reduceDIte]; exact (hpre v hv).choose_spec
  let T₀ : Finset (Fin n) := V.image pick
  have hT₀_card : T₀.card = 3 := (Finset.card_image_of_injOn fun u hu v hv h => by
    rw [← hfpick u hu, ← hfpick v hv, h]).trans hVcard
  have hT₀_inj : Set.InjOn f' (T₀ : Set (Fin n)) := fun x hx y hy hxy => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    rw [hfpick u hu, hfpick v hv] at hxy; rw [hxy]
  by_cases hcyc0 : IsCyclicSeq (T₀.sort.map f')
  · refine mem_orientedMonoid_iff_or_rhoPerm.mpr (Or.inl <|
      (mem_orientationPreservingMonoid_iff_forall_inj_width_three (by omega)).mpr fun S hS hi => ?_)
    exact isOrientationPreservingPartial_res_iff.mpr
      ((isCyclicSeq_eq_of_forall_inj_width_four hr' h4' hS hT₀_card hi hT₀_inj).mpr hcyc0)
  · refine mem_orientedMonoid_iff_or_rhoPerm.mpr (Or.inr <|
      (mem_orientationPreservingMonoid_iff_forall_inj_width_three
        (by change 3 ≤ mapRank (⇑(rhoPerm n) ∘ f'); rw [mapRank_comp_perm_left]; omega)).mpr
        fun S hS hi => ?_)
    have hi' : Set.InjOn f' (S : Set (Fin n)) :=
      fun x hx y hy h => hi hx hy (congrArg (rhoPerm n) h)
    have hnc : ¬ IsCyclicSeq (S.sort.map f') :=
      mt (isCyclicSeq_eq_of_forall_inj_width_four hr' h4' hS hT₀_card hi' hT₀_inj).mp hcyc0
    have hanti : IsAntiCyclicSeq (S.sort.map f') :=
      not_not.mp (mt (isCyclicSeq_iff_not_isAntiCyclicSeq_of_card_three hS hi').mpr hnc)
    exact isOrientationPreservingPartial_res_iff.mpr (by
      change IsCyclicSeq (S.sort.map (⇑(rhoPerm n) ∘ f'))
      rw [← List.map_map, isCyclicSeq_map_rhoPerm_iff]; exact hanti)

private theorem cyclicDescentCount_four_strictAnti {n : ℕ} {a b c d : Fin n}
    (hab : b < a) (hbc : c < b) (hcd : d < c) : ¬ IsCyclicSeq [a, b, c, d] := by
  rw [isCyclicSeq_def, cyclicDescentCount_def, Finset.card_filter]
  let l : List (Fin n) := [a, b, c, d]
  have hsum : (∑ i : Fin 4, if l[(i.1 + 1) % 4]'(Nat.mod_lt _ (by omega)) < l[i.1]
      then (1 : ℕ) else 0) =
      (if b < a then 1 else 0) + (if c < b then 1 else 0) +
        (if d < c then 1 else 0) + (if a < d then 1 else 0) := Fin.sum_univ_four _
  change ¬ (∑ i : Fin 4, if l[(i.1 + 1) % 4]'(Nat.mod_lt _ (by omega)) < l[i.1]
      then (1 : ℕ) else 0) ≤ 1
  rw [hsum]; simp [hab, hbc, hcd]; omega

private theorem monotone_of_OP_of_forall_inj_width_four_monotone {n : ℕ}
    {f : Function.End (Fin n)} (hr : 4 ≤ mapRank f) (hOP : f ∈ orientationPreservingMonoid n)
    (h4 : ∀ S : Finset (Fin n), S.card = 4 → Set.InjOn f (S : Set (Fin n)) →
      IsMonotonePartial (PFun.res f (S : Set (Fin n)))) : Monotone f := by
  let f' : Fin n → Fin n := f; change Monotone f'
  intro a b hab; by_contra hgt; rw [not_le] at hgt
  have hlt : a < b := lt_of_le_of_ne hab (fun h => hgt.ne (congrArg f' h.symm))
  have hr' : 4 ≤ mapRank f' := hr
  have hcard2 : 1 < (((Finset.univ.image f').erase (f' a)).erase (f' b)).card := by
    rw [mapRank_def] at hr'
    have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.image f') (a := f' a)
    have h2 := Finset.pred_card_le_card_erase
      (s := (Finset.univ.image f').erase (f' a)) (a := f' b)
    omega
  obtain ⟨_, _, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp hcard2
  have hu1 := Finset.mem_erase.mp hu; have hu2 := Finset.mem_erase.mp hu1.2
  have hv1 := Finset.mem_erase.mp hv; have hv2 := Finset.mem_erase.mp hv1.2
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hu2.2; obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hv2.2
  let S : Finset (Fin n) := {a, b, c, d}
  have hinj : Set.InjOn f' (S : Set (Fin n)) := fun x hx y hy hxy => by
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd hxy hgt.ne' | exact absurd hxy hgt.ne |
        exact absurd hxy.symm hu2.1 | exact absurd hxy.symm hv2.1 | exact absurd hxy.symm hu1.1 |
        exact absurd hxy.symm hv1.1 | exact absurd hxy hu2.1 | exact absurd hxy hu1.1 |
        exact absurd hxy huv | exact absurd hxy hv2.1 | exact absurd hxy hv1.1 |
        exact absurd hxy.symm huv
  have hne_ac : a ≠ c := fun h => hu2.1 (congrArg f' h.symm)
  have hne_ad : a ≠ d := fun h => hv2.1 (congrArg f' h.symm)
  have hne_bc : b ≠ c := fun h => hu1.1 (congrArg f' h.symm)
  have hne_bd : b ≠ d := fun h => hv1.1 (congrArg f' h.symm)
  have hScard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hlt.ne, hne_ac, hne_ad]),
      Finset.card_insert_of_notMem (by simp [hne_bc, hne_bd]),
      Finset.card_pair (fun h => huv (congrArg f' h))]
  rcases isMonotonePartial_res_iff.mp (h4 S hScard hinj) with hinc | hdec
  · exact not_lt_of_ge (hinc (by simp [S]) (by simp [S]) hab) hgt
  · have hcyc := isCyclicSeq_res_of_mem_OP hOP S
    have hlen : S.sort.length = 4 := (Finset.length_sort _).trans hScard
    match hsort : S.sort with
    | [x₁, x₂, x₃, x₄] =>
      have hpw := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort S)
      rw [hsort] at hpw
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hpw
      have hx₁ : x₁ ∈ S := (Finset.mem_sort _).mp (by rw [hsort]; simp)
      have hx₂ : x₂ ∈ S := (Finset.mem_sort _).mp (by rw [hsort]; simp)
      have hx₃ : x₃ ∈ S := (Finset.mem_sort _).mp (by rw [hsort]; simp)
      have hx₄ : x₄ ∈ S := (Finset.mem_sort _).mp (by rw [hsort]; simp)
      rw [hsort] at hcyc
      exact cyclicDescentCount_four_strictAnti
        (lt_of_le_of_ne (hdec hx₁ hx₂ hpw.1.1.le) (fun h => hpw.1.1.ne' (hinj hx₂ hx₁ h)))
        (lt_of_le_of_ne (hdec hx₂ hx₃ hpw.2.1.1.le) (fun h => hpw.2.1.1.ne' (hinj hx₃ hx₂ h)))
        (lt_of_le_of_ne (hdec hx₃ hx₄ hpw.2.2.1.le) (fun h => hpw.2.2.1.ne' (hinj hx₄ hx₃ h))) hcyc
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [hsort] at hlen

/-- Width-4 injective restriction characterization of $M_n$ for transformations of rank at least
`4`. -/
theorem mem_monotoneMonoid_iff_forall_inj_width_four {n : ℕ} {f : Function.End (Fin n)}
    (hr : 4 ≤ mapRank f) :
    f ∈ monotoneMonoid n ↔
      ∀ S : Finset (Fin n), S.card = 4 → Set.InjOn f (S : Set (Fin n)) →
        IsMonotonePartial (PFun.res f (S : Set (Fin n))) := by
  let f' : Fin n → Fin n := f
  refine ⟨fun hf S _ _ => isMonotonePartial_res_iff.mpr
    ((mem_monotoneMonoid_iff.mp hf).elim (fun h => Or.inl (h.monotoneOn _))
      (fun h => Or.inr (h.antitoneOn _))), fun h4 => ?_⟩
  have hOR : f ∈ orientedMonoid n := (mem_orientedMonoid_iff_forall_inj_width_four hr).mpr
    fun S hS hinj => (h4 S hS hinj).isOrientedPartial
  rcases mem_orientedMonoid_iff_or_rhoPerm.mp hOR with hOP | hrevOP
  · exact mem_monotoneMonoid_iff.mpr
      (Or.inl (monotone_of_OP_of_forall_inj_width_four_monotone hr hOP h4))
  · let rf : Function.End (Fin n) := ⇑(rhoPerm n) ∘ f'
    have h4' : ∀ S : Finset (Fin n), S.card = 4 → Set.InjOn rf (S : Set (Fin n)) →
        IsMonotonePartial (PFun.res rf (S : Set (Fin n))) := fun S hS hinj => by
      have hinj' : Set.InjOn f' (S : Set (Fin n)) := fun x hx y hy h =>
        hinj hx hy (congrArg (rhoPerm n) h)
      rw [isMonotonePartial_res_iff]
      exact (isMonotonePartial_res_iff.mp (h4 S hS hinj')).elim
        (fun hinc => Or.inr fun x hx y hy hxy => (rhoPerm_strictAnti n).antitone (hinc hx hy hxy))
        (fun hdec => Or.inl fun x hx y hy hxy => (rhoPerm_strictAnti n).antitone (hdec hx hy hxy))
    have hrf_rank : 4 ≤ mapRank rf := by
      change 4 ≤ mapRank (⇑(rhoPerm n) ∘ f'); rw [mapRank_comp_perm_left]; exact hr
    have hmono' : Monotone rf :=
      monotone_of_OP_of_forall_inj_width_four_monotone hrf_rank hrevOP h4'
    refine mem_monotoneMonoid_iff.mpr (Or.inr fun x y hxy => ?_)
    have hle : rhoPerm n (rhoPerm n (f' y)) ≤ rhoPerm n (rhoPerm n (f' x)) :=
      (rhoPerm_strictAnti n).antitone (hmono' hxy)
    have hid : ∀ z : Fin n, rhoPerm n (rhoPerm n z) = z := fun z => by
      change (rhoPerm n * rhoPerm n) z = z; rw [rhoPerm_mul_self]; rfl
    rwa [hid, hid] at hle

/-- Width-2 injective restriction characterization of $O_n$. -/
theorem mem_orderPreservingMonoid_iff_forall_inj_width_two {n : ℕ} {f : Function.End (Fin n)} :
    f ∈ orderPreservingMonoid n ↔
      ∀ S : Finset (Fin n), S.card = 2 → Set.InjOn f (S : Set (Fin n)) →
        IsOrderPreservingPartial (PFun.res f (S : Set (Fin n))) := by
  let f' : Fin n → Fin n := f
  refine ⟨fun hf S _ _ => isOrderPreservingPartial_res_iff.mpr
    ((mem_orderPreservingMonoid_iff.mp hf).monotoneOn _), fun h2 => ?_⟩
  rw [mem_orderPreservingMonoid_iff]; change Monotone f'
  intro x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  by_cases hfx : f' x = f' y
  · exact hfx.le
  have hinj : Set.InjOn f' ({x, y} : Finset (Fin n)) := fun a ha b hb hab => by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | rfl | exact absurd hab hfx | exact absurd hab.symm hfx
  exact isOrderPreservingPartial_res_iff.mp (h2 {x, y} (Finset.card_pair hlt.ne) hinj)
    (by simp) (by simp) hxy

/-- Summary of injective-restriction (transversal) characterizations for $OR_n$, $M_n$, $OP_n$,
and $O_n$. -/
theorem transversals {n : ℕ} (f : Function.End (Fin n)) :
    (4 ≤ mapRank f →
      (f ∈ orientedMonoid n ↔
        ∀ S : Finset (Fin n), S.card = 4 → Set.InjOn f (S : Set (Fin n)) →
          IsOrientedPartial (PFun.res f (S : Set (Fin n))))) ∧
    (4 ≤ mapRank f →
      (f ∈ monotoneMonoid n ↔
        ∀ S : Finset (Fin n), S.card = 4 → Set.InjOn f (S : Set (Fin n)) →
          IsMonotonePartial (PFun.res f (S : Set (Fin n))))) ∧
    (3 ≤ mapRank f →
      (f ∈ orientationPreservingMonoid n ↔
        ∀ S : Finset (Fin n), S.card = 3 → Set.InjOn f (S : Set (Fin n)) →
          IsOrientationPreservingPartial (PFun.res f (S : Set (Fin n))))) ∧
    (1 ≤ mapRank f →
      (f ∈ orderPreservingMonoid n ↔
        ∀ S : Finset (Fin n), S.card = 2 → Set.InjOn f (S : Set (Fin n)) →
          IsOrderPreservingPartial (PFun.res f (S : Set (Fin n))))) :=
  ⟨mem_orientedMonoid_iff_forall_inj_width_four,
    mem_monotoneMonoid_iff_forall_inj_width_four,
    mem_orientationPreservingMonoid_iff_forall_inj_width_three,
    fun _ => mem_orderPreservingMonoid_iff_forall_inj_width_two⟩

end Papers.arxiv_2402_05777
