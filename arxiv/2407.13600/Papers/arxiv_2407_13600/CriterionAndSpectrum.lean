module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Spherically
   orderable groups", arXiv:2407.13600, https://arxiv.org/abs/2407.13600. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.CircularExtension.BiCircular
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2407_13600.Defs

import Mathlib.Tactic.FinCases

/-!
# Orderability Criteria, Subgroup Monotonicity, Derivative Actions, and Generation Rank

This module establishes the foundational structural theorems for $n$-spherically ordered groups:
- Identification of $2$-spherical orders with linear orders and $2$-spherical orderability with
  bi-orderability (`Group.IsBiOrderable`) and total spherical orderability.
- Construction of bi-invariant $3$-spherical orders from circular order cocycles, showing
  every bi-circularly orderable group satisfies `3 ∈ sphericalSpectrum G` (while the converse
  is refuted in `Counterexamples.lean` on `Fin 4` and `ZMod 3 × ZMod 3`).
- Subgroup monotonicity of the spherical spectrum $\mathrm{Sp}_{\mathrm{so}}(G)$ and hereditary
  closure of (almost) total and (almost) empty spherical orderability.
- The permutation criterion (`th_sp_cr`) characterizing bi-invariant $n$-spherical orders via the
  absence of induced odd permutations on injective tuples, together with its specializations to
  $n = 2$ (`cor_lin_cr`) and $n = 3$ (`cor_circ_cr`).
- Decomposition $K_n = K_n^0 \dot{\cup} K_n^1$, dual bi-invariant orders, the derivative subgroup
  $S(G, K_n)$ acting on $K_n^0$ and its commutativity characterization (`rem_sp_perm`),
  the rank of generation $\mathrm{rk}_S(K_n)$ and its abelian finiteness theorem (`rem_sp_perm2`),
  and $<$-coordinated $n$-ary relations (`ev_od`).

## Main declarations

- `Papers.arxiv_2407_13600.linearOrderOfSphericalTwo`,
  `Papers.arxiv_2407_13600.mem_sphericalSpectrum_two_iff_isBiOrderable`,
  `Papers.arxiv_2407_13600.isTotallySphericallyOrderable_of_isBiOrderable`,
  `Papers.arxiv_2407_13600.mem_sphericalSpectrum_two_iff_isTotallySphericallyOrderable`.
- `Papers.arxiv_2407_13600.sphericalThreeOfCocycle`,
  `Papers.arxiv_2407_13600.isSphericalOrder_sphericalThreeOfCocycle`,
  `Papers.arxiv_2407_13600.mem_sphericalSpectrum_three_of_isBiCircularlyOrderable`.
- `Papers.arxiv_2407_13600.sphericalSpectrum_antitone_of_injective`,
  `Papers.arxiv_2407_13600.sphericalSpectrum_subgroup`,
  `Papers.arxiv_2407_13600.IsTotallySphericallyOrderable.subgroup`,
  `Papers.arxiv_2407_13600.IsAlmostTotallySphericallyOrderable.subgroup`,
  `Papers.arxiv_2407_13600.IsNotSphericallyOrderable.of_subgroup`,
  `Papers.arxiv_2407_13600.IsAlmostNotSphericallyOrderable.of_subgroup`.
- `Papers.arxiv_2407_13600.isBiInvariantSphericalOrder_iff_not_odd_perm`,
  `Papers.arxiv_2407_13600.isBiInvariantSphericalOrder_two_iff`,
  `Papers.arxiv_2407_13600.isBiInvariantSphericalOrder_three_iff`,
  `Papers.arxiv_2407_13600.IsBiInvariantSphericalOrder.dual`.
- `Papers.arxiv_2407_13600.strictSphericalSubrelation`,
  `Papers.arxiv_2407_13600.StrictSphericalCarrier`,
  `Papers.arxiv_2407_13600.derivativeSubgroup`,
  `Papers.arxiv_2407_13600.derivativeSubgroup_mul_comm_iff`,
  `Papers.arxiv_2407_13600.generationRank`,
  `Papers.arxiv_2407_13600.finite_orbitQuotient_derivativeSubgroup_iff_finite`.
- `Papers.arxiv_2407_13600.IsCycliclyCoordinated`,
  `Papers.arxiv_2407_13600.sphericalClosure`,
  `Papers.arxiv_2407_13600.isBiInvariantSphericalOrder_sphericalClosure_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.13600`, Section 2,
lines 102–115, 163–315, 346–367).

## Formalization notes

See `Papers/arxiv_2407_13600/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2407_13600

/-! ### Correspondence for $n = 2$ (linear orders) and $n = 3$ (circular orders) -/

/-- Canonical `LinearOrder` on `X` induced by a $2$-spherical order `K` (`main.tex:102–115`). -/
@[instance_reducible]
noncomputable def linearOrderOfSphericalTwo {X : Type*} {K : (Fin 2 → X) → Prop}
    (hK : IsSphericalOrder (by omega : 2 ≤ 2) K) : LinearOrder X where
  le a b := K ![a, b]
  le_refl a := by
    have hninj : ¬ Function.Injective (![a, a] : Fin 2 → X) := fun hinj ↦ by
      have h01 : (0 : Fin 2) = 1 := @hinj 0 1 rfl
      exact absurd h01 (by decide)
    exact hK.not_injective_mem hninj
  le_antisymm a b hab hba := by
    by_contra hne
    have hinj : Function.Injective (![a, b] : Fin 2 → X) := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all
    have hswap : (![a, b] : Fin 2 → X) ∘ Equiv.swap 0 1 = ![b, a] := by
      ext i; fin_cases i <;> rfl
    exact hK.not_swap_of_injective (by decide : (0 : Fin 2) ≠ 1) hinj hab (hswap ▸ hba)
  le_trans a b c hab hbc := by
    obtain ⟨i, hi⟩ := hK.exists_update ![a, b] hab c
    fin_cases i
    · have hi' : K ![c, b] := by
        convert hi using 1
        ext k; fin_cases k <;> rfl
      by_cases hbc_eq : b = c
      · rwa [← hbc_eq]
      · have hinj : Function.Injective (![b, c] : Fin 2 → X) := by
          intro u v huv
          fin_cases u <;> fin_cases v <;> simp_all
        have hswap : (![b, c] : Fin 2 → X) ∘ Equiv.swap 0 1 = ![c, b] := by
          ext k; fin_cases k <;> rfl
        exact absurd (hswap ▸ hi')
          (hK.not_swap_of_injective (by decide : (0 : Fin 2) ≠ 1) hinj hbc)
    · have hi' : K ![a, c] := by
        convert hi using 1
        ext k; fin_cases k <;> rfl
      exact hi'
  le_total a b := by
    have hswap : (![a, b] : Fin 2 → X) ∘ Equiv.swap 0 1 = ![b, a] := by
      ext k; fin_cases k <;> rfl
    simpa only [hswap] using hK.mem_or_swap (by decide : (0 : Fin 2) < 1) ![a, b]
  toDecidableLE := Classical.decRel _

/-- Unfolding `≤` in `linearOrderOfSphericalTwo`. -/
theorem linearOrderOfSphericalTwo_le_iff {X : Type*} {K : (Fin 2 → X) → Prop}
    (hK : IsSphericalOrder (by omega : 2 ≤ 2) K) (a b : X) :
    (linearOrderOfSphericalTwo hK).le a b ↔ K ![a, b] := Iff.rfl

/-- Every bi-ordered group is bi-invariantly $n$-spherically ordered by `linearSphericalOrder n G`
for every `2 ≤ n`. -/
theorem isBiInvariantSphericalOrder_linearSphericalOrder_of_biOrdered (G : Type*) [Group G]
    [LinearOrder G] [MulLeftMono G] [MulRightMono G] {n : ℕ} (hn : 2 ≤ n) :
    IsBiInvariantSphericalOrder hn (linearSphericalOrder n G) where
  isSphericalOrder := isSphericalOrder_linearSphericalOrder hn G
  mul_right x y hx := by
    simp only [linearSphericalOrder_iff] at hx ⊢
    rcases hx with hninj | ⟨σ, hσ, hm⟩
    · exact Or.inl fun hinj ↦ hninj fun a b hab ↦ hinj (congrArg (· * y) hab)
    · exact Or.inr ⟨σ, hσ, fun a b hab ↦ mul_lt_mul_left (hm hab) y⟩
  mul_left x y hx := by
    simp only [linearSphericalOrder_iff] at hx ⊢
    rcases hx with hninj | ⟨σ, hσ, hm⟩
    · exact Or.inl fun hinj ↦ hninj fun a b hab ↦ hinj (congrArg (y * ·) hab)
    · exact Or.inr ⟨σ, hσ, fun a b hab ↦ mul_lt_mul_right (hm hab) y⟩

/-- A group `G` has `2 ∈ sphericalSpectrum G` if and only if `G` is bi-orderable
(`Group.IsBiOrderable G`, `main.tex:163–166`). -/
theorem mem_sphericalSpectrum_two_iff_isBiOrderable (G : Type*) [Group G] :
    2 ∈ sphericalSpectrum G ↔ Group.IsBiOrderable G := by
  rw [mem_sphericalSpectrum_iff, isNSphericallyOrderable_iff,
    Group.isBiOrderable_iff_exists_mulMono]
  refine ⟨fun ⟨_, K, hK⟩ ↦ ?_, fun ⟨l, hL, hR⟩ ↦ ?_⟩
  · let _ : LinearOrder G := linearOrderOfSphericalTwo hK.isSphericalOrder
    refine ⟨inferInstance, ⟨fun c a b hab ↦ ?_⟩, ⟨fun c a b hab ↦ ?_⟩⟩
    · have h1 : K (fun i : Fin 2 ↦ c * (![a, b] : Fin 2 → G) i) := hK.mul_left ![a, b] c hab
      have heq : (fun i : Fin 2 ↦ c * (![a, b] : Fin 2 → G) i) = ![c * a, c * b] := by
        ext i; fin_cases i <;> rfl
      rwa [heq] at h1
    · have h1 : K (fun i : Fin 2 ↦ (![a, b] : Fin 2 → G) i * c) := hK.mul_right ![a, b] c hab
      have heq : (fun i : Fin 2 ↦ (![a, b] : Fin 2 → G) i * c) = ![a * c, b * c] := by
        ext i; fin_cases i <;> rfl
      rwa [heq] at h1
  · let _ : LinearOrder G := l
    have _ : MulLeftMono G := hL
    have _ : MulRightMono G := hR
    exact ⟨by omega, linearSphericalOrder 2 G,
      isBiInvariantSphericalOrder_linearSphericalOrder_of_biOrdered G (by omega)⟩

/-- Every bi-orderable group is totally spherically orderable. -/
theorem isTotallySphericallyOrderable_of_isBiOrderable {G : Type*} [Group G]
    (hG : Group.IsBiOrderable G) : IsTotallySphericallyOrderable G := by
  obtain ⟨l, hL, hR⟩ := Group.isBiOrderable_iff_exists_mulMono.mp hG
  let _ : LinearOrder G := l
  have _ : MulLeftMono G := hL
  have _ : MulRightMono G := hR
  rw [isTotallySphericallyOrderable_iff]
  refine Set.Subset.antisymm (fun _ hn ↦ hn.two_le) fun n hn ↦ ?_
  exact ⟨hn, linearSphericalOrder n G,
    isBiInvariantSphericalOrder_linearSphericalOrder_of_biOrdered G hn⟩

/-- A group `G` has `2 ∈ sphericalSpectrum G` if and only if `G` is totally spherically
orderable. -/
theorem mem_sphericalSpectrum_two_iff_isTotallySphericallyOrderable (G : Type*) [Group G] :
    2 ∈ sphericalSpectrum G ↔ IsTotallySphericallyOrderable G := by
  rw [mem_sphericalSpectrum_two_iff_isBiOrderable]
  refine ⟨isTotallySphericallyOrderable_of_isBiOrderable, fun htot ↦ ?_⟩
  rw [← mem_sphericalSpectrum_two_iff_isBiOrderable, htot]
  exact (by omega : 2 ≤ 2)

private lemma inj_vec3_iff {X : Type*} (a b c : X) :
    Function.Injective (![a, b, c] : Fin 3 → X) ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  constructor
  · intro hinj
    exact ⟨fun h ↦ absurd (@hinj 0 1 h) (by decide),
      fun h ↦ absurd (@hinj 0 2 h) (by decide),
      fun h ↦ absurd (@hinj 1 2 h) (by decide)⟩
  · rintro ⟨hab, hac, hbc⟩ u v huv
    fin_cases u <;> fin_cases v <;> simp_all

/-- Canonical $3$-spherical order on `X` induced by a circular order cocycle `φ`. -/
def sphericalThreeOfCocycle {X : Type*} (φ : X × X × X → ℤ) (x : Fin 3 → X) : Prop :=
  0 ≤ φ (x 0, x 1, x 2)

private lemma even_perm_fin3_cases :
    ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 →
      (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨
      (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
      (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) := by decide

private lemma odd_perm_fin3_cases :
    ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = -1 →
      σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 := by decide

private lemma lt_fin3_cases :
    ∀ i j : Fin 3, i < j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by decide

/-- Every circular order cocycle `φ` induces a $3$-spherical order via `sphericalThreeOfCocycle`. -/
theorem isSphericalOrder_sphericalThreeOfCocycle {X : Type*} {φ : X × X × X → ℤ}
    (hφ : Order.Circular.IsCircularOrderCocycle φ) :
    IsSphericalOrder (by omega : 2 ≤ 3) (sphericalThreeOfCocycle φ) where
  perm_even σ hσ x hx := by
    simp only [sphericalThreeOfCocycle, Function.comp_apply] at hx ⊢
    rcases even_perm_fin3_cases σ hσ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rwa [h0, h1, h2]
    · rw [h0, h1, h2, hφ.cyclic]
      exact hx
    · rw [h0, h1, h2, ← hφ.cyclic]
      exact hx
  swap_iff_not_injective {i j} hij x := by
    simp only [sphericalThreeOfCocycle, Function.comp_apply]
    have hdiag : φ (x 0, x 1, x 2) = 0 ↔ ¬ Function.Injective x := by
      have hx_eq : (![x 0, x 1, x 2] : Fin 3 → X) = x := by
        ext k; fin_cases k <;> rfl
      rw [hφ.eq_zero_iff (x 0, x 1, x 2), Order.Circular.mem_tripleDiag_iff]
      rw [← hx_eq, inj_vec3_iff]
      tauto
    have h01 := hφ.swap_fst_snd (x 0) (x 1) (x 2)
    have h12 := hφ.swap_snd_thd (x 0) (x 1) (x 2)
    have h02 := hφ.reverse (x 0) (x 1) (x 2)
    rcases lt_fin3_cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change 0 ≤ φ (x 0, x 1, x 2) ∧ 0 ≤ φ (x 1, x 0, x 2) ↔ ¬ Function.Injective x
      rw [← hdiag]; omega
    · change 0 ≤ φ (x 0, x 1, x 2) ∧ 0 ≤ φ (x 2, x 1, x 0) ↔ ¬ Function.Injective x
      rw [← hdiag]; omega
    · change 0 ≤ φ (x 0, x 1, x 2) ∧ 0 ≤ φ (x 0, x 2, x 1) ↔ ¬ Function.Injective x
      rw [← hdiag]; omega
  exists_update x hx t := by
    simp only [sphericalThreeOfCocycle] at hx ⊢
    have hcoc := hφ.cocycle t (x 0) (x 1) (x 2)
    have h1 := hφ.swap_fst_snd t (x 0) (x 2)
    have h2 := hφ.cyclic t (x 0) (x 1)
    by_cases hu0 : 0 ≤ φ (t, x 1, x 2)
    · refine ⟨0, ?_⟩; simpa using hu0
    · by_cases hu1 : 0 ≤ φ (x 0, t, x 2)
      · refine ⟨1, ?_⟩; simpa using hu1
      · refine ⟨2, ?_⟩
        simp only [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self]
        omega
  mem_or_swap {i j} hij x := by
    simp only [sphericalThreeOfCocycle, Function.comp_apply]
    have h01 := hφ.swap_fst_snd (x 0) (x 1) (x 2)
    have h12 := hφ.swap_snd_thd (x 0) (x 1) (x 2)
    have h02 := hφ.reverse (x 0) (x 1) (x 2)
    rcases lt_fin3_cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change 0 ≤ φ (x 0, x 1, x 2) ∨ 0 ≤ φ (x 1, x 0, x 2); omega
    · change 0 ≤ φ (x 0, x 1, x 2) ∨ 0 ≤ φ (x 2, x 1, x 0); omega
    · change 0 ≤ φ (x 0, x 1, x 2) ∨ 0 ≤ φ (x 0, x 2, x 1); omega

/-- Every bi-circularly orderable group `G` (`Order.Circular.IsBiCircularlyOrderable G`) satisfies
`3 ∈ sphericalSpectrum G` (`main.tex:164–166`; see `Counterexamples.lean` for the proof that the
converse fails on `ZMod 3 × ZMod 3` because `(nso3)` is strictly weaker than circular
transitivity). -/
theorem mem_sphericalSpectrum_three_of_isBiCircularlyOrderable {G : Type*} [Group G]
    (hG : Order.Circular.IsBiCircularlyOrderable G) :
    3 ∈ sphericalSpectrum G := by
  obtain ⟨φ, hφ⟩ := Order.Circular.isBiCircularlyOrderable_iff.mp hG
  refine ⟨by omega, sphericalThreeOfCocycle φ,
    ⟨isSphericalOrder_sphericalThreeOfCocycle hφ.isCircularOrderCocycle,
      fun x y hx ↦ ?_, fun x y hx ↦ ?_⟩⟩
  · simp only [sphericalThreeOfCocycle] at hx ⊢
    rwa [hφ.map_mul_right]
  · simp only [sphericalThreeOfCocycle] at hx ⊢
    rwa [hφ.map_mul_left]

/-! ### Subgroup monotonicity and hereditary corollaries -/

/-- Pullback of $n$-spherical orderability along an injective group homomorphism. -/
@[to_additive
  /-- Pullback of $n$-spherical orderability along an injective additive group homomorphism. -/]
theorem IsNSphericallyOrderable.of_injective {G H : Type*} [Group G] [Group H] {n : ℕ}
    (hG : IsNSphericallyOrderable n G) (f : H →* G) (hf : Function.Injective f) :
    IsNSphericallyOrderable n H := by
  obtain ⟨hn, K, hK⟩ := hG
  refine ⟨hn, fun x ↦ K (f ∘ x),
    ⟨hK.isSphericalOrder.comp_injective hf, fun x y hx ↦ ?_, fun x y hx ↦ ?_⟩⟩
  · have heq : f ∘ (fun i ↦ x i * y) = fun i ↦ (f ∘ x) i * f y := by
      ext i; simp [Function.comp_apply, map_mul]
    rw [heq]
    exact hK.mul_right (f ∘ x) (f y) hx
  · have heq : f ∘ (fun i ↦ y * x i) = fun i ↦ f y * (f ∘ x) i := by
      ext i; simp [Function.comp_apply, map_mul]
    rw [heq]
    exact hK.mul_left (f ∘ x) (f y) hx

/-- Every subgroup of an $n$-spherically orderable group is $n$-spherically orderable
(`Remark \label{rem_spher0}`). -/
@[to_additive
  /-- Every additive subgroup of an $n$-spherically orderable additive group is $n$-spherically
  orderable. -/]
theorem IsNSphericallyOrderable.subgroup {G : Type*} [Group G] {n : ℕ}
    (hG : IsNSphericallyOrderable n G) (H : Subgroup G) : IsNSphericallyOrderable n H :=
  hG.of_injective H.subtype H.subtype_injective

/-- Contravariance of `sphericalSpectrum` under injective group homomorphisms. -/
@[to_additive addSphericalSpectrum_antitone_of_injective
  /-- Contravariance of `addSphericalSpectrum` under injective additive homomorphisms. -/]
theorem sphericalSpectrum_antitone_of_injective {G H : Type*} [Group G] [Group H]
    (f : H →* G) (hf : Function.Injective f) :
    sphericalSpectrum G ⊆ sphericalSpectrum H :=
  fun _ hn ↦ hn.of_injective f hf

/-- **Monotonicity of the spherical spectrum** (`Proposition \label{pr_sp_mon}`):
if `H ≤ G`, then `sphericalSpectrum G ⊆ sphericalSpectrum H`. -/
@[to_additive addSphericalSpectrum_addSubgroup
  /-- **Monotonicity of the spherical spectrum**: if `H ≤ G`, then
  `addSphericalSpectrum G ⊆ addSphericalSpectrum H`. -/]
theorem sphericalSpectrum_subgroup {G : Type*} [Group G] (H : Subgroup G) :
    sphericalSpectrum G ⊆ sphericalSpectrum H :=
  sphericalSpectrum_antitone_of_injective H.subtype H.subtype_injective

/-- Any subgroup of a totally spherically orderable group is totally spherically orderable
(`Corollary \label{cor_tot}`, total case). -/
@[to_additive
  /-- Any additive subgroup of a totally spherically orderable additive group is totally
  spherically orderable. -/]
theorem IsTotallySphericallyOrderable.subgroup {G : Type*} [Group G]
    (hG : IsTotallySphericallyOrderable G) (H : Subgroup G) :
    IsTotallySphericallyOrderable H := by
  rw [isTotallySphericallyOrderable_iff] at hG ⊢
  refine Set.Subset.antisymm (fun _ hn ↦ hn.two_le) ?_
  rw [← hG]
  exact sphericalSpectrum_subgroup H

/-- Any subgroup of an almost totally spherically orderable group is almost totally spherically
orderable (`Corollary \label{cor_tot}`, almost total case). -/
@[to_additive
  /-- Any additive subgroup of an almost totally spherically orderable additive group is almost
  totally spherically orderable. -/]
theorem IsAlmostTotallySphericallyOrderable.subgroup {G : Type*} [Group G]
    (hG : IsAlmostTotallySphericallyOrderable G) (H : Subgroup G) :
    IsAlmostTotallySphericallyOrderable H :=
  hG.subset (Set.compl_subset_compl.mpr (sphericalSpectrum_subgroup H))

/-- If a subgroup `H ≤ G` is not spherically orderable in any way, then neither is `G`
(`Corollary \label{cor_nordaw}`, empty-spectrum case). -/
@[to_additive
  /-- If an additive subgroup `H ≤ G` is not spherically orderable in any way, then neither is
  `G`. -/]
theorem IsNotSphericallyOrderable.of_subgroup {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsNotSphericallyOrderable H) : IsNotSphericallyOrderable G := by
  rw [isNotSphericallyOrderable_iff] at hH ⊢
  exact Set.eq_empty_of_subset (hH ▸ sphericalSpectrum_subgroup H) rfl

/-- If a subgroup `H ≤ G` is almost not spherically orderable in any way, then neither is `G`
(`Corollary \label{cor_nordaw}`, finite-spectrum case). -/
@[to_additive
  /-- If an additive subgroup `H ≤ G` is almost not spherically orderable in any way, then neither
  is `G`. -/]
theorem IsAlmostNotSphericallyOrderable.of_subgroup {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsAlmostNotSphericallyOrderable H) : IsAlmostNotSphericallyOrderable G :=
  hH.subset (sphericalSpectrum_subgroup H)

/-! ### Permutation criterion (`Theorem \label{th_sp_cr}`) and specializations -/

/-- **Permutation criterion for $n$-spherical orderability** (`Theorem \label{th_sp_cr}`):
an $n$-spherical order `K` on a group `G` is bi-invariant if and only if for every injective
tuple `a` with `K a`, every `b : G`, and every `a'` with `K a'`, neither `(a · b)` nor `(b · a)`
equals `a' ∘ σ` for an odd permutation `σ`. -/
@[to_additive isAddBiInvariantSphericalOrder_iff_not_odd_perm
  /-- **Permutation criterion for $n$-spherical orderability** (additive form):
  an $n$-spherical order `K` on an additive group `G` is bi-invariant if and only if for every
  injective tuple `a` with `K a`, every `b : G`, and every `a'` with `K a'`, neither `(a + b)`
  nor `(b + a)` equals `a' ∘ σ` for an odd permutation `σ`. -/]
theorem isBiInvariantSphericalOrder_iff_not_odd_perm {G : Type*} [Group G] {n : ℕ} (hn : 2 ≤ n)
    {K : (Fin n → G) → Prop} (hK : IsSphericalOrder hn K) :
    IsBiInvariantSphericalOrder hn K ↔
      (∀ (a : Fin n → G), Function.Injective a → K a → ∀ (b : G) (a' : Fin n → G), K a' →
        ∀ σ : Equiv.Perm (Fin n), (fun i ↦ a i * b) = a' ∘ σ → Equiv.Perm.sign σ = 1) ∧
      (∀ (a : Fin n → G), Function.Injective a → K a → ∀ (b : G) (a' : Fin n → G), K a' →
        ∀ σ : Equiv.Perm (Fin n), (fun i ↦ b * a i) = a' ∘ σ → Equiv.Perm.sign σ = 1) := by
  refine ⟨fun hbi ↦ ⟨fun a ha hKa b a' hKa' σ heq ↦ ?_, fun a ha hKa b a' hKa' σ heq ↦ ?_⟩,
    fun ⟨hr, hl⟩ ↦ ⟨hK, fun x b hKx ↦ ?_, fun x b hKx ↦ ?_⟩⟩
  · have hKσ : K (a' ∘ σ) := heq ▸ hbi.mul_right a b hKa
    have hinj' : Function.Injective a' := by
      have hinj_ab : Function.Injective (a' ∘ σ) := heq ▸ fun i j hij ↦ ha (mul_right_cancel hij)
      intro u v huv
      have hsymm : σ.symm u = σ.symm v := hinj_ab (by simp [Function.comp_apply, huv])
      exact σ.symm.injective hsymm
    exact ((hK.perm_iff_sign_eq_one hinj' σ).mp hKσ).mp hKa'
  · have hKσ : K (a' ∘ σ) := heq ▸ hbi.mul_left a b hKa
    have hinj' : Function.Injective a' := by
      have hinj_ba : Function.Injective (a' ∘ σ) := heq ▸ fun i j hij ↦ ha (mul_left_cancel hij)
      intro u v huv
      have hsymm : σ.symm u = σ.symm v := hinj_ba (by simp [Function.comp_apply, huv])
      exact σ.symm.injective hsymm
    exact ((hK.perm_iff_sign_eq_one hinj' σ).mp hKσ).mp hKa'
  · by_cases hinj : Function.Injective x
    · have hi : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
      rcases hK.mem_or_swap hi (fun i ↦ x i * b) with hmem | hswap
      · exact hmem
      · exfalso
        have hsign : Equiv.Perm.sign (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) = 1 :=
          hr x hinj hKx b ((fun i ↦ x i * b) ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) hswap
            (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) (by ext k; simp [Function.comp_apply])
        rw [Equiv.Perm.sign_swap hi.ne] at hsign
        exact absurd hsign (by decide)
    · exact hK.not_injective_mem fun hinj' ↦ hinj fun i j hij ↦
        hinj' (congrArg (· * b) hij)
  · by_cases hinj : Function.Injective x
    · have hi : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
      rcases hK.mem_or_swap hi (fun i ↦ b * x i) with hmem | hswap
      · exact hmem
      · exfalso
        have hsign : Equiv.Perm.sign (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) = 1 :=
          hl x hinj hKx b ((fun i ↦ b * x i) ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) hswap
            (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) (by ext k; simp [Function.comp_apply])
        rw [Equiv.Perm.sign_swap hi.ne] at hsign
        exact absurd hsign (by decide)
    · exact hK.not_injective_mem fun hinj' ↦ hinj fun i j hij ↦
        hinj' (congrArg (b * ·) hij)

/-- If `K` is a bi-invariant $n$-spherical order on `G`, then so is its dual
`dualSphericalOrder K` (`Remark \label{rem_sp_perm}`). -/
@[to_additive
  /-- If `K` is a bi-invariant $n$-spherical order on an additive group `G`, then so is its dual
  `dualSphericalOrder K`. -/]
theorem IsBiInvariantSphericalOrder.dual {G : Type*} [Group G] {n : ℕ} {hn : 2 ≤ n}
    {K : (Fin n → G) → Prop} (hK : IsBiInvariantSphericalOrder hn K) :
    IsBiInvariantSphericalOrder hn (dualSphericalOrder K) where
  isSphericalOrder := hK.isSphericalOrder.dual
  mul_right x y hx := by
    simp only [dualSphericalOrder_iff] at hx ⊢
    rcases hx with hnK | hninj
    · left
      intro hKy
      have h1 := hK.mul_right (fun i ↦ x i * y) y⁻¹ hKy
      have heq : (fun i ↦ x i * y * y⁻¹) = x := by ext i; simp
      rw [heq] at h1
      exact hnK h1
    · right
      intro hinj
      exact hninj fun i j hij ↦ hinj (congrArg (· * y) hij)
  mul_left x y hx := by
    simp only [dualSphericalOrder_iff] at hx ⊢
    rcases hx with hnK | hninj
    · left
      intro hKy
      have h1 := hK.mul_left (fun i ↦ y * x i) y⁻¹ hKy
      have heq : (fun i ↦ y⁻¹ * (y * x i)) = x := by ext i; simp
      rw [heq] at h1
      exact hnK h1
    · right
      intro hinj
      exact hninj fun i j hij ↦ hinj (congrArg (y * ·) hij)

/-- Specialization of `Theorem \label{th_sp_cr}` to $n = 2$ (`Corollary \label{cor_lin_cr}`):
a $2$-spherical order `K` on `G` is bi-invariant iff for every `a₁ ≠ a₂` with `K ![a₁, a₂]` and
every `b : G`, neither `(a₁ * b, a₂ * b)` nor `(b * a₁, b * a₂)` is the transpose `(a'₂, a'₁)`
of some `(a'₁, a'₂)` in `K`. -/
theorem isBiInvariantSphericalOrder_two_iff {G : Type*} [Group G] {K : (Fin 2 → G) → Prop}
    (hK : IsSphericalOrder (by omega : 2 ≤ 2) K) :
    IsBiInvariantSphericalOrder (by omega : 2 ≤ 2) K ↔
      (∀ a₁ a₂ : G, a₁ ≠ a₂ → K ![a₁, a₂] → ∀ b a'₁ a'₂ : G, K ![a'₁, a'₂] →
        ¬ (a₁ * b = a'₂ ∧ a₂ * b = a'₁)) ∧
      (∀ a₁ a₂ : G, a₁ ≠ a₂ → K ![a₁, a₂] → ∀ b a'₁ a'₂ : G, K ![a'₁, a'₂] →
        ¬ (b * a₁ = a'₂ ∧ b * a₂ = a'₁)) := by
  have hperm2 : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
  rw [isBiInvariantSphericalOrder_iff_not_odd_perm (by omega) hK]
  refine and_congr ?_ ?_
  · constructor
    · intro h a₁ a₂ hne hKa b a'₁ a'₂ hKa' ⟨h1, h2⟩
      have heq : (fun i : Fin 2 ↦ (![a₁, a₂] : Fin 2 → G) i * b) =
          ![a'₁, a'₂] ∘ Equiv.swap 0 1 := by
        ext i; fin_cases i <;> simp [h1, h2]
      have hsign := h ![a₁, a₂] (by intro u v huv; fin_cases u <;> fin_cases v <;> simp_all)
        hKa b ![a'₁, a'₂] hKa' (Equiv.swap 0 1) heq
      rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at hsign
      exact absurd hsign (by decide)
    · intro h a ha hKa b a' hKa' σ heq
      rcases hperm2 σ with rfl | rfl
      · rfl
      · exfalso
        have ha_eq : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
        have ha'_eq : a' = ![a' 0, a' 1] := by ext i; fin_cases i <;> rfl
        refine h (a 0) (a 1) (ha.ne (by decide)) (ha_eq ▸ hKa) b (a' 0) (a' 1) (ha'_eq ▸ hKa')
          ⟨congrFun heq 0, congrFun heq 1⟩
  · constructor
    · intro h a₁ a₂ hne hKa b a'₁ a'₂ hKa' ⟨h1, h2⟩
      have heq : (fun i : Fin 2 ↦ b * (![a₁, a₂] : Fin 2 → G) i) =
          ![a'₁, a'₂] ∘ Equiv.swap 0 1 := by
        ext i; fin_cases i <;> simp [h1, h2]
      have hsign := h ![a₁, a₂] (by intro u v huv; fin_cases u <;> fin_cases v <;> simp_all)
        hKa b ![a'₁, a'₂] hKa' (Equiv.swap 0 1) heq
      rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at hsign
      exact absurd hsign (by decide)
    · intro h a ha hKa b a' hKa' σ heq
      rcases hperm2 σ with rfl | rfl
      · rfl
      · exfalso
        have ha_eq : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
        have ha'_eq : a' = ![a' 0, a' 1] := by ext i; fin_cases i <;> rfl
        refine h (a 0) (a 1) (ha.ne (by decide)) (ha_eq ▸ hKa) b (a' 0) (a' 1) (ha'_eq ▸ hKa')
          ⟨congrFun heq 0, congrFun heq 1⟩

/-- Specialization of `Theorem \label{th_sp_cr}` to $n = 3$ (`Corollary \label{cor_circ_cr}`):
since the only odd permutations in $S_3$ are transpositions, a $3$-spherical order `K` on `G` is
bi-invariant iff for every injective triple `a` in `K`, every `b : G`, every `a'` in `K`, and
every transposition `Equiv.swap i j` (`i < j`), neither `(a · b)` nor `(b · a)` equals
`a' ∘ Equiv.swap i j`. -/
theorem isBiInvariantSphericalOrder_three_iff {G : Type*} [Group G] {K : (Fin 3 → G) → Prop}
    (hK : IsSphericalOrder (by omega : 2 ≤ 3) K) :
    IsBiInvariantSphericalOrder (by omega : 2 ≤ 3) K ↔
      (∀ (a : Fin 3 → G), Function.Injective a → K a → ∀ (b : G) (a' : Fin 3 → G), K a' →
        ∀ {i j : Fin 3}, i < j → (fun k ↦ a k * b) ≠ a' ∘ Equiv.swap i j) ∧
      (∀ (a : Fin 3 → G), Function.Injective a → K a → ∀ (b : G) (a' : Fin 3 → G), K a' →
        ∀ {i j : Fin 3}, i < j → (fun k ↦ b * a k) ≠ a' ∘ Equiv.swap i j) := by
  rw [isBiInvariantSphericalOrder_iff_not_odd_perm (by omega) hK]
  refine and_congr ?_ ?_
  · constructor
    · intro h a ha hKa b a' hKa' i j hij heq
      have hsign := h a ha hKa b a' hKa' (Equiv.swap i j) heq
      rw [Equiv.Perm.sign_swap hij.ne] at hsign
      exact absurd hsign (by decide)
    · intro h a ha hKa b a' hKa' σ heq
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
      · exact hsign
      · exfalso
        rcases odd_perm_fin3_cases σ hsign with rfl | rfl | rfl
        · exact h a ha hKa b a' hKa' (by decide : (0 : Fin 3) < 1) heq
        · exact h a ha hKa b a' hKa' (by decide : (1 : Fin 3) < 2) heq
        · exact h a ha hKa b a' hKa' (by decide : (0 : Fin 3) < 2) heq
  · constructor
    · intro h a ha hKa b a' hKa' i j hij heq
      have hsign := h a ha hKa b a' hKa' (Equiv.swap i j) heq
      rw [Equiv.Perm.sign_swap hij.ne] at hsign
      exact absurd hsign (by decide)
    · intro h a ha hKa b a' hKa' σ heq
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
      · exact hsign
      · exfalso
        rcases odd_perm_fin3_cases σ hsign with rfl | rfl | rfl
        · exact h a ha hKa b a' hKa' (by decide : (0 : Fin 3) < 1) heq
        · exact h a ha hKa b a' hKa' (by decide : (1 : Fin 3) < 2) heq
        · exact h a ha hKa b a' hKa' (by decide : (0 : Fin 3) < 2) heq

/-! ### Decomposition $K_n = K_n^0 \dot{\cup} K_n^1$, derivative group $S(G,n)$, and rank of
generation (`Remarks \label{rem_sp_perm}` and `\label{rem_sp_perm2}`) -/

/-- The injective subrelation $K_n^0 = \{x \in K_n \mid \mathrm{Injective}(x)\}$
(`Remark \label{rem_sp_perm}`, `main.tex:238–241`). -/
def strictSphericalSubrelation {X : Type*} {n : ℕ} (K : (Fin n → X) → Prop)
    (x : Fin n → X) : Prop :=
  K x ∧ Function.Injective x

/-- The repeated-coordinate relation $K_n^1 = \{x \in X^n \mid \neg \mathrm{Injective}(x)\}$
(`Remark \label{rem_sp_perm}`, `main.tex:240–241`). -/
def repeatedTupleRelation (X : Type*) (n : ℕ) (x : Fin n → X) : Prop :=
  ¬ Function.Injective x

/-- Disjoint decomposition $K_n = K_n^0 \dot{\cup} K_n^1$ (`main.tex:240`). -/
theorem IsSphericalOrder.mem_iff_strict_or_repeated {X : Type*} {n : ℕ} {hn : 2 ≤ n}
    {K : (Fin n → X) → Prop} (hK : IsSphericalOrder hn K) (x : Fin n → X) :
    K x ↔ strictSphericalSubrelation K x ∨ repeatedTupleRelation X n x := by
  by_cases hinj : Function.Injective x
  · simp [strictSphericalSubrelation, repeatedTupleRelation, hinj]
  · simp [strictSphericalSubrelation, repeatedTupleRelation, hinj, hK.not_injective_mem hinj]

/-- Disjointness of $K_n^0$ and $K_n^1$. -/
theorem strictSphericalSubrelation_disjoint_repeated {X : Type*} {n : ℕ}
    (K : (Fin n → X) → Prop) (x : Fin n → X) :
    ¬ (strictSphericalSubrelation K x ∧ repeatedTupleRelation X n x) :=
  fun ⟨⟨_, hinj⟩, hninj⟩ ↦ hninj hinj

/-- Any $n$-spherical order $K_n$ is uniquely determined by its strict subrelation $K_n^0$
(`Remark \label{rem_sp_perm}`, `main.tex:238–241`). -/
theorem IsSphericalOrder.eq_of_strictSphericalSubrelation_eq {X : Type*} {n : ℕ} {hn : 2 ≤ n}
    {K₁ K₂ : (Fin n → X) → Prop} (hK₁ : IsSphericalOrder hn K₁) (hK₂ : IsSphericalOrder hn K₂)
    (heq : strictSphericalSubrelation K₁ = strictSphericalSubrelation K₂) : K₁ = K₂ := by
  ext x
  rw [hK₁.mem_iff_strict_or_repeated, hK₂.mem_iff_strict_or_repeated, heq]

/-- Carrier type $K_n^0$ of injective $n$-tuples belonging to $K_n$. -/
abbrev StrictSphericalCarrier {X : Type*} {n : ℕ} (K : (Fin n → X) → Prop) : Type _ :=
  {x : Fin n → X // K x ∧ Function.Injective x}

/-- Whenever `X` admits an injective $n$-tuple (`|X| ≥ n`), `StrictSphericalCarrier K` is
nonempty. -/
theorem nonempty_strictSphericalCarrier_of_embedding {X : Type*} {n : ℕ} {hn : 2 ≤ n}
    {K : (Fin n → X) → Prop} (hK : IsSphericalOrder hn K) (f : Fin n ↪ X) :
    Nonempty (StrictSphericalCarrier K) := by
  have hi : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  rcases hK.mem_or_swap hi f with hKf | hKswap
  · exact ⟨⟨f, hKf, f.injective⟩⟩
  · exact ⟨⟨f ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, hKswap,
      f.injective.comp (Equiv.injective _)⟩⟩

/-- Left multiplication operator $l_b$ on $n$-tuples of `G` (`Remark \label{rem_sp_perm}`). -/
def derivativeLeftMul {G : Type*} [Mul G] (n : ℕ) (b : G) (x : Fin n → G) : Fin n → G :=
  fun i ↦ b * x i

/-- Right multiplication operator $r_b$ on $n$-tuples of `G` (`Remark \label{rem_sp_perm}`). -/
def derivativeRightMul {G : Type*} [Mul G] (n : ℕ) (b : G) (x : Fin n → G) : Fin n → G :=
  fun i ↦ x i * b

/-- Coordinate-permutation operator on $n$-tuples (`Remark \label{rem_sp_perm}`). -/
def derivativePerm {X : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → X) : Fin n → X :=
  x ∘ σ

/-- For `b ≠ 1`, neither $r_b$ nor $l_b$ fixes any coordinate (`main.tex:235–236`). -/
theorem derivativeMul_ne_self_of_ne_one {G : Type*} [Group G] {n : ℕ} {b : G} (hb : b ≠ 1)
    (x : Fin n → G) (i : Fin n) :
    derivativeRightMul n b x i ≠ x i ∧ derivativeLeftMul n b x i ≠ x i :=
  ⟨fun hr ↦ hb (mul_left_cancel (hr.trans (mul_one (x i)).symm)),
    fun hl ↦ hb (mul_right_cancel (hl.trans (one_mul (x i)).symm))⟩

/-- Any element `b : G` stabilizing an $n$-element subset `{x_0, ..., x_{n-1}}` on the right or
left in a bi-invariantly $n$-spherically ordered group induces an even permutation
(`main.tex:232–235`). -/
theorem IsBiInvariantSphericalOrder.sign_eq_one_of_stabilizer {G : Type*} [Group G] {n : ℕ}
    {hn : 2 ≤ n} {K : (Fin n → G) → Prop} (hK : IsBiInvariantSphericalOrder hn K)
    {x : Fin n → G} (hx : Function.Injective x) {b : G} {σ : Equiv.Perm (Fin n)}
    (hstab : (fun i ↦ x i * b) = x ∘ σ ∨ (fun i ↦ b * x i) = x ∘ σ) :
    Equiv.Perm.sign σ = 1 := by
  have hcrit := (isBiInvariantSphericalOrder_iff_not_odd_perm hn hK.isSphericalOrder).mp hK
  have hi : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  let s : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  rcases hK.isSphericalOrder.mem_or_swap hi x with hKx | hKxs
  · rcases hstab with hr | hl
    · exact hcrit.1 x hx hKx b x hKx σ hr
    · exact hcrit.2 x hx hKx b x hKx σ hl
  · have hxs_inj : Function.Injective (x ∘ s) := hx.comp s.injective
    rcases hstab with hr | hl
    · have hr' : (fun i ↦ (x ∘ s) i * b) = (x ∘ s) ∘ (s⁻¹ * σ * s) := by
        ext i; simp [Function.comp_apply, congrFun hr (s i)]
      have hsign := hcrit.1 (x ∘ s) hxs_inj hKxs b (x ∘ s) hKxs (s⁻¹ * σ * s) hr'
      simp only [map_mul, map_inv] at hsign
      rwa [mul_right_comm, inv_mul_cancel, one_mul] at hsign
    · have hl' : (fun i ↦ b * (x ∘ s) i) = (x ∘ s) ∘ (s⁻¹ * σ * s) := by
        ext i; simp [Function.comp_apply, congrFun hl (s i)]
      have hsign := hcrit.2 (x ∘ s) hxs_inj hKxs b (x ∘ s) hKxs (s⁻¹ * σ * s) hl'
      simp only [map_mul, map_inv] at hsign
      rwa [mul_right_comm, inv_mul_cancel, one_mul] at hsign

/-- Left multiplication $l_b$ commutes with every coordinate permutation `σ`
(`Remark \label{rem_sp_perm}`). -/
theorem derivativeLeftMul_comm_derivativePerm {G : Type*} [Mul G] {n : ℕ} (b : G)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → G) :
    derivativeLeftMul n b (derivativePerm σ x) = derivativePerm σ (derivativeLeftMul n b x) := rfl

/-- Right multiplication $r_b$ commutes with every coordinate permutation `σ`
(`Remark \label{rem_sp_perm}`). -/
theorem derivativeRightMul_comm_derivativePerm {G : Type*} [Mul G] {n : ℕ} (b : G)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → G) :
    derivativeRightMul n b (derivativePerm σ x) = derivativePerm σ (derivativeRightMul n b x) := rfl

/-- When `b ∈ Subgroup.center G`, $l_b = r_b$ on $n$-tuples (`main.tex:254–255`). -/
theorem derivativeLeftMul_eq_derivativeRightMul_of_mem_center {G : Type*} [Group G] (n : ℕ)
    {b : G} (hb : b ∈ Subgroup.center G) :
    derivativeLeftMul n b = derivativeRightMul n b := by
  ext x i
  exact (Subgroup.mem_center_iff.mp hb (x i)).symm

/-- In a commutative group `G`, $l_b = r_b$ on $n$-tuples (`Remark \label{rem_sp_perm}`). -/
theorem derivativeLeftMul_eq_derivativeRightMul {G : Type*} [CommGroup G] (n : ℕ) (b : G) :
    derivativeLeftMul n b = derivativeRightMul n b := by
  ext x i
  exact mul_comm b (x i)

/-- Invertible unary operation on `StrictSphericalCarrier K` induced by an even permutation
$\sigma \in A_n$ (`Remark \label{rem_sp_perm}`, `main.tex:242–245`). -/
def derivativeEvenPerm {X : Type*} {n : ℕ} {hn : 2 ≤ n} {K : (Fin n → X) → Prop}
    (hK : IsSphericalOrder hn K) (σ : Equiv.Perm (Fin n)) (hσ : Equiv.Perm.sign σ = 1) :
    Equiv.Perm (StrictSphericalCarrier K) where
  toFun x := ⟨x.1 ∘ σ, hK.perm_even σ hσ x.1 x.2.1, x.2.2.comp σ.injective⟩
  invFun x := ⟨x.1 ∘ ⇑σ⁻¹, hK.perm_even σ⁻¹ (by simp [hσ]) x.1 x.2.1, x.2.2.comp σ⁻¹.injective⟩
  left_inv x := by ext i; simp [Function.comp_apply]
  right_inv x := by ext i; simp [Function.comp_apply]

/-- Evaluation of `derivativeEvenPerm`. -/
@[simp]
theorem derivativeEvenPerm_apply_coe {X : Type*} {n : ℕ} {hn : 2 ≤ n} {K : (Fin n → X) → Prop}
    (hK : IsSphericalOrder hn K) (σ : Equiv.Perm (Fin n)) (hσ : Equiv.Perm.sign σ = 1)
    (x : StrictSphericalCarrier K) (i : Fin n) :
    (derivativeEvenPerm hK σ hσ x).1 i = x.1 (σ i) := rfl

/-- Invertible unary operation $l_b$ on `StrictSphericalCarrier K` (`main.tex:244–248`). -/
def derivativeLeftAct {G : Type*} [Group G] {n : ℕ} {hn : 2 ≤ n} {K : (Fin n → G) → Prop}
    (hK : IsBiInvariantSphericalOrder hn K) (b : G) :
    Equiv.Perm (StrictSphericalCarrier K) where
  toFun x := ⟨fun i ↦ b * x.1 i, hK.mul_left x.1 b x.2.1, fun _ _ h ↦ x.2.2 (mul_left_cancel h)⟩
  invFun x := ⟨fun i ↦ b⁻¹ * x.1 i, hK.mul_left x.1 b⁻¹ x.2.1,
    fun _ _ h ↦ x.2.2 (mul_left_cancel h)⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

/-- Evaluation of `derivativeLeftAct`. -/
@[simp]
theorem derivativeLeftAct_apply_coe {G : Type*} [Group G] {n : ℕ} {hn : 2 ≤ n}
    {K : (Fin n → G) → Prop} (hK : IsBiInvariantSphericalOrder hn K) (b : G)
    (x : StrictSphericalCarrier K) (i : Fin n) :
    (derivativeLeftAct hK b x).1 i = b * x.1 i := rfl

/-- Invertible unary operation $r_b$ on `StrictSphericalCarrier K` (`main.tex:244–248`). -/
def derivativeRightAct {G : Type*} [Group G] {n : ℕ} {hn : 2 ≤ n} {K : (Fin n → G) → Prop}
    (hK : IsBiInvariantSphericalOrder hn K) (b : G) :
    Equiv.Perm (StrictSphericalCarrier K) where
  toFun x := ⟨fun i ↦ x.1 i * b, hK.mul_right x.1 b x.2.1, fun _ _ h ↦ x.2.2 (mul_right_cancel h)⟩
  invFun x := ⟨fun i ↦ x.1 i * b⁻¹, hK.mul_right x.1 b⁻¹ x.2.1,
    fun _ _ h ↦ x.2.2 (mul_right_cancel h)⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

/-- Evaluation of `derivativeRightAct`. -/
@[simp]
theorem derivativeRightAct_apply_coe {G : Type*} [Group G] {n : ℕ} {hn : 2 ≤ n}
    {K : (Fin n → G) → Prop} (hK : IsBiInvariantSphericalOrder hn K) (b : G)
    (x : StrictSphericalCarrier K) (i : Fin n) :
    (derivativeRightAct hK b x).1 i = x.1 i * b := rfl

/-- Inverse and identity laws $(l_b)^{-1} = l_{b^{-1}}$, $(r_b)^{-1} = r_{b^{-1}}$,
$l_1 = r_1 = \mathrm{id}$ (`main.tex:247–250`). -/
theorem derivativeAct_inv_and_one {G : Type*} [Group G] {n : ℕ} {hn : 2 ≤ n}
    {K : (Fin n → G) → Prop} (hK : IsBiInvariantSphericalOrder hn K) (b : G) :
    (derivativeLeftAct hK b)⁻¹ = derivativeLeftAct hK b⁻¹ ∧
    (derivativeRightAct hK b)⁻¹ = derivativeRightAct hK b⁻¹ ∧
    derivativeLeftAct hK 1 = 1 ∧
    derivativeRightAct hK 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x i <;> simp [derivativeLeftAct, derivativeRightAct]

/-- Every even coordinate permutation commutes with $l_b$ and $r_b$ in $\mathrm{Perm}(K_n^0)$
(`main.tex:256–257`). -/
theorem derivativeEvenPerm_comm_derivativeAct {G : Type*} [Group G] {n : ℕ} {hn : 2 ≤ n}
    {K : (Fin n → G) → Prop} (hK : IsBiInvariantSphericalOrder hn K)
    (σ : Equiv.Perm (Fin n)) (hσ : Equiv.Perm.sign σ = 1) (b : G) :
    derivativeEvenPerm hK.isSphericalOrder σ hσ * derivativeLeftAct hK b =
      derivativeLeftAct hK b * derivativeEvenPerm hK.isSphericalOrder σ hσ ∧
    derivativeEvenPerm hK.isSphericalOrder σ hσ * derivativeRightAct hK b =
      derivativeRightAct hK b * derivativeEvenPerm hK.isSphericalOrder σ hσ := by
  constructor <;> ext x i <;> rfl

/-- The alternating coordinate-permutation subgroup of $\mathrm{Perm}(K_n^0)$. -/
def derivativeEvenPermSubgroup {X : Type*} {n : ℕ} {hn : 2 ≤ n} {K : (Fin n → X) → Prop}
    (hK : IsSphericalOrder hn K) : Subgroup (Equiv.Perm (StrictSphericalCarrier K)) :=
  Subgroup.closure {f | ∃ (σ : Equiv.Perm (Fin n)) (hσ : Equiv.Perm.sign σ = 1),
    f = derivativeEvenPerm hK σ hσ}

/-- The derivative group $S = S(G, K_n) \le \mathrm{Perm}(K_n^0)$ generated by $A_n$ and
$S' = \{l_b, r_b \mid b \in G\}$ (`Remark \label{rem_sp_perm}`, `main.tex:248–256`). -/
def derivativeSubgroup {G : Type*} [Group G] {n : ℕ} {hn : 2 ≤ n} {K : (Fin n → G) → Prop}
    (hK : IsBiInvariantSphericalOrder hn K) : Subgroup (Equiv.Perm (StrictSphericalCarrier K)) :=
  Subgroup.closure ({f | ∃ (σ : Equiv.Perm (Fin n)) (hσ : Equiv.Perm.sign σ = 1),
      f = derivativeEvenPerm hK.isSphericalOrder σ hσ} ∪
    {f | ∃ b : G, f = derivativeLeftAct hK b ∨ f = derivativeRightAct hK b})

/-- **Commutativity Characterization of the Derivative Group $S(G, K_n)$**
(`Remark \label{rem_sp_perm}`, `main.tex:259–261`): when $|G| \ge n$ (witnessed by `Fin n ↪ G`),
the derivative group $S(G, K_n)$ is commutative if and only if $n \le 3$ and $G$ is commutative. -/
theorem derivativeSubgroup_mul_comm_iff {G : Type*} [Group G] {n : ℕ} {hn : 2 ≤ n}
    {K : (Fin n → G) → Prop} (hK : IsBiInvariantSphericalOrder hn K) (emb : Fin n ↪ G) :
    (∀ u v : derivativeSubgroup hK, u * v = v * u) ↔
      (n ≤ 3 ∧ ∀ a b : G, a * b = b * a) := by
  obtain ⟨x₀⟩ := nonempty_strictSphericalCarrier_of_embedding hK.isSphericalOrder emb
  let genSet : Set (Equiv.Perm (StrictSphericalCarrier K)) :=
    {f | ∃ (σ : Equiv.Perm (Fin n)) (hσ : Equiv.Perm.sign σ = 1),
      f = derivativeEvenPerm hK.isSphericalOrder σ hσ} ∪
    {f | ∃ b : G, f = derivativeLeftAct hK b ∨ f = derivativeRightAct hK b}
  constructor
  · intro hcomm
    refine ⟨?_, fun a b ↦ ?_⟩
    · by_contra hn_gt
      have hn4 : 4 ≤ n := by omega
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let i2 : Fin n := ⟨2, by omega⟩
      let i3 : Fin n := ⟨3, by omega⟩
      have hi01 : i0 ≠ i1 := Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)
      have hi23 : i2 ≠ i3 := Fin.ne_of_val_ne (by dsimp [i2, i3]; omega)
      have hi12 : i1 ≠ i2 := Fin.ne_of_val_ne (by dsimp [i1, i2]; omega)
      have hi02 : i0 ≠ i2 := Fin.ne_of_val_ne (by dsimp [i0, i2]; omega)
      have hi03 : i0 ≠ i3 := Fin.ne_of_val_ne (by dsimp [i0, i3]; omega)
      have hi13 : i1 ≠ i3 := Fin.ne_of_val_ne (by dsimp [i1, i3]; omega)
      let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i0 i1 * Equiv.swap i2 i3
      let σ₂ : Equiv.Perm (Fin n) := Equiv.swap i0 i1 * Equiv.swap i1 i2
      have hσ₁ : Equiv.Perm.sign σ₁ = 1 := by
        simp [σ₁, Equiv.Perm.sign_swap hi01, Equiv.Perm.sign_swap hi23]
      have hσ₂ : Equiv.Perm.sign σ₂ = 1 := by
        simp [σ₂, Equiv.Perm.sign_swap hi01, Equiv.Perm.sign_swap hi12]
      let u : derivativeSubgroup hK :=
        ⟨derivativeEvenPerm hK.isSphericalOrder σ₁ hσ₁,
          Subgroup.subset_closure (Or.inl ⟨σ₁, hσ₁, rfl⟩)⟩
      let v : derivativeSubgroup hK :=
        ⟨derivativeEvenPerm hK.isSphericalOrder σ₂ hσ₂,
          Subgroup.subset_closure (Or.inl ⟨σ₂, hσ₂, rfl⟩)⟩
      have huv := congrArg (fun w : derivativeSubgroup hK ↦ (w.1 x₀).1 i2) (hcomm u v)
      simp only [u, v, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
        derivativeEvenPerm_apply_coe] at huv
      have h_lhs : σ₂ (σ₁ i2) = i3 := by
        have h1 : σ₁ i2 = i3 := by
          simp [σ₁, Equiv.swap_apply_of_ne_of_ne hi03.symm hi13.symm]
        have h2 : σ₂ i3 = i3 := by
          simp [σ₂, Equiv.swap_apply_of_ne_of_ne hi13.symm hi23.symm,
            Equiv.swap_apply_of_ne_of_ne hi03.symm hi13.symm]
        rw [h1, h2]
      have h_rhs : σ₁ (σ₂ i2) = i1 := by
        have h1 : σ₂ i2 = i0 := by simp [σ₂]
        have h2 : σ₁ i0 = i1 := by
          simp [σ₁, Equiv.swap_apply_of_ne_of_ne hi02 hi03]
        rw [h1, h2]
      rw [h_lhs, h_rhs] at huv
      exact hi13 (x₀.2.2 huv).symm
    · let u : derivativeSubgroup hK :=
        ⟨derivativeLeftAct hK a, Subgroup.subset_closure (Or.inr ⟨a, Or.inl rfl⟩)⟩
      let v : derivativeSubgroup hK :=
        ⟨derivativeLeftAct hK b, Subgroup.subset_closure (Or.inr ⟨b, Or.inl rfl⟩)⟩
      have huv := congrArg (fun w : derivativeSubgroup hK ↦ (w.1 x₀).1 ⟨0, by omega⟩) (hcomm u v)
      simp only [u, v, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
        derivativeLeftAct_apply_coe] at huv
      rw [← mul_assoc, ← mul_assoc] at huv
      exact mul_right_cancel huv
  · rintro ⟨hn3, hG_comm⟩
    have hgen_comm : ∀ g₁ ∈ genSet, ∀ g₂ ∈ genSet, Commute g₁ g₂ := by
      rintro g₁ (⟨σ₁, hσ₁, rfl⟩ | ⟨b₁, hb₁⟩) g₂ (⟨σ₂, hσ₂, rfl⟩ | ⟨b₂, hb₂⟩)
      · change _ * _ = _ * _
        ext x i
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, derivativeEvenPerm_apply_coe]
        have hn_cases : n = 2 ∨ n = 3 := by omega
        rcases hn_cases with rfl | rfl
        · have heven2 : ∀ τ : Equiv.Perm (Fin 2), Equiv.Perm.sign τ = 1 → τ = 1 := by decide
          rw [heven2 σ₁ hσ₁, heven2 σ₂ hσ₂]
        · have heven3 : ∀ τ₁ τ₂ : Equiv.Perm (Fin 3),
              Equiv.Perm.sign τ₁ = 1 → Equiv.Perm.sign τ₂ = 1 →
              ∀ k : Fin 3, τ₁ (τ₂ k) = τ₂ (τ₁ k) := by decide
          exact congrArg x.1 (heven3 σ₂ σ₁ hσ₂ hσ₁ i)
      · rcases hb₂ with rfl | rfl
        · exact (derivativeEvenPerm_comm_derivativeAct hK σ₁ hσ₁ b₂).1
        · exact (derivativeEvenPerm_comm_derivativeAct hK σ₁ hσ₁ b₂).2
      · rcases hb₁ with rfl | rfl
        · exact (derivativeEvenPerm_comm_derivativeAct hK σ₂ hσ₂ b₁).1.symm
        · exact (derivativeEvenPerm_comm_derivativeAct hK σ₂ hσ₂ b₁).2.symm
      · have hl_eq_r : ∀ b : G, derivativeRightAct hK b = derivativeLeftAct hK b := by
          intro b; ext x i; exact (hG_comm b (x.1 i)).symm
        rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl
        · change _ * _ = _ * _; ext x i; simp [← mul_assoc, hG_comm b₁ b₂]
        · rw [hl_eq_r b₂]; change _ * _ = _ * _; ext x i; simp [← mul_assoc, hG_comm b₁ b₂]
        · rw [hl_eq_r b₁]; change _ * _ = _ * _; ext x i; simp [← mul_assoc, hG_comm b₁ b₂]
        · rw [hl_eq_r b₁, hl_eq_r b₂]; change _ * _ = _ * _
          ext x i; simp [← mul_assoc, hG_comm b₁ b₂]
    have hcomm_gen_closure : ∀ g₁ ∈ genSet, ∀ v ∈ Subgroup.closure genSet, Commute g₁ v := by
      intro g₁ hg₁ v hv
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hv
      · intro g₂ hg₂; exact hgen_comm g₁ hg₁ g₂ hg₂
      · exact Commute.one_right g₁
      · intro x y _ _ hx hy; exact hx.mul_right hy
      · intro x _ hx; exact hx.inv_right
    intro u v
    apply Subtype.ext
    change Commute u.1 v.1
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ u.2
    · intro g₁ hg₁; exact hcomm_gen_closure g₁ hg₁ v.1 v.2
    · exact Commute.one_left v.1
    · intro x y _ _ hx hy; exact hx.mul_left hy
    · intro x _ hx; exact hx.inv_left

/-- **Rank of generation** $\mathrm{rk}_S(K_n) = \mathrm{rk}_S(K_n^0)$
(`Remark \label{rem_sp_perm2}`, `main.tex:294–297`): the cardinal number of orbits of
`derivativeSubgroup hK` on $K_n^0$. -/
noncomputable def generationRank {G : Type*} [Group G] {n : ℕ} {hn : 2 ≤ n}
    {K : (Fin n → G) → Prop} (hK : IsBiInvariantSphericalOrder hn K) : Cardinal :=
  Cardinal.mk (MulAction.orbitRel.Quotient (derivativeSubgroup hK) (StrictSphericalCarrier K))

private lemma abelian_orbit_form {G : Type*} [CommGroup G] {n : ℕ} {hn : 2 ≤ n}
    {K : (Fin n → G) → Prop} (hK : IsBiInvariantSphericalOrder hn K)
    {x y : StrictSphericalCarrier K}
    (horb : y ∈ MulAction.orbit (derivativeSubgroup hK) x) :
    ∃ (σ : Equiv.Perm (Fin n)) (b : G),
      Equiv.Perm.sign σ = 1 ∧ y.1 = fun i ↦ x.1 (σ i) * b := by
  obtain ⟨g, rfl⟩ := horb
  let P : Equiv.Perm (StrictSphericalCarrier K) → Prop := fun f ↦
    ∃ (σ : Equiv.Perm (Fin n)) (b : G), Equiv.Perm.sign σ = 1 ∧
      ∀ z : StrictSphericalCarrier K, (f z).1 = fun i ↦ z.1 (σ i) * b
  have hP : P g.1 := by
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ g.2
    · rintro f (⟨σ, hσ, rfl⟩ | ⟨b, rfl | rfl⟩)
      · exact ⟨σ, 1, hσ, fun z ↦ by ext i; simp⟩
      · exact ⟨1, b, map_one _, fun z ↦ by ext i; simp [mul_comm]⟩
      · exact ⟨1, b, map_one _, fun z ↦ by ext i; simp⟩
    · exact ⟨1, 1, map_one _, fun z ↦ by ext i; simp⟩
    · intro f₁ f₂ _ _ ⟨σ₁, b₁, hσ₁, hf₁⟩ ⟨σ₂, b₂, hσ₂, hf₂⟩
      refine ⟨σ₂ * σ₁, b₂ * b₁, by simp [hσ₁, hσ₂], fun z ↦ ?_⟩
      ext i
      change ((f₁ (f₂ z)).1) i = z.1 (σ₂ (σ₁ i)) * (b₂ * b₁)
      rw [hf₁ (f₂ z), hf₂ z]
      dsimp only
      rw [mul_assoc]
    · intro f _ ⟨σ, b, hσ, hf⟩
      refine ⟨σ⁻¹, b⁻¹, by simp [hσ], fun z ↦ ?_⟩
      ext i
      have hz := congrFun (hf (f.symm z)) (σ.symm i)
      have happ : f (f.symm z) = z := f.apply_symm_apply z
      rw [happ] at hz
      have hσ_cancel : σ (σ.symm i) = i := σ.apply_symm_apply i
      rw [hσ_cancel] at hz
      exact eq_mul_inv_of_mul_eq hz.symm
  obtain ⟨σ, b, hσ, hf⟩ := hP
  exact ⟨σ, b, hσ, hf x⟩

/-- **Abelian Finiteness Characterization for Orbits of $S(G, K_n)$**
(`Remark \label{rem_sp_perm2}`, `main.tex:299–302`): for an abelian group `G` and any
bi-invariant $n$-spherical order `K` on `G`, the orbit space $K_n^0 / S(G, K_n)$ is finite
if and only if `G` is finite. -/
theorem finite_orbitQuotient_derivativeSubgroup_iff_finite {G : Type*} [CommGroup G] {n : ℕ}
    {hn : 2 ≤ n} {K : (Fin n → G) → Prop} (hK : IsBiInvariantSphericalOrder hn K) :
    Finite (MulAction.orbitRel.Quotient (derivativeSubgroup hK) (StrictSphericalCarrier K)) ↔
      Finite G := by
  classical
  let Q := MulAction.orbitRel.Quotient (derivativeSubgroup hK) (StrictSphericalCarrier K)
  refine ⟨fun hQ_fin ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hG_inf
  have _ : Infinite G := not_finite_iff_infinite.mp hG_inf
  let U : Set G := insert 1
    (⋃ q : Q, Set.range fun p : Fin n × Fin n ↦
      (Quotient.out q).1 p.1 * ((Quotient.out q).1 p.2)⁻¹)
  have hU_fin : U.Finite :=
    (Set.finite_iUnion fun q : Q ↦ Set.finite_range _).insert 1
  have huniv : (Set.univ : Set G) ⊆ U := by
    intro g _
    by_cases hg1 : g = 1
    · rw [hg1]; exact Set.mem_insert 1 _
    · let e : ℕ ↪ G := Infinite.natEmbedding G
      let badOne : Finset ℕ := (Finset.range (n + 2)).filter (fun m ↦ e m = 1)
      let badG : Finset ℕ := (Finset.range (n + 2)).filter (fun m ↦ e m = g)
      have hbadOne_le : badOne.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
        e.injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      have hbadG_le : badG.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
        e.injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      let goodNat : Finset ℕ := ((Finset.range (n + 2)) \ badOne) \ badG
      have hgood_card : n ≤ goodNat.card := by
        change n ≤ (((Finset.range (n + 2)) \ badOne) \ badG).card
        have h1 : n + 1 ≤ ((Finset.range (n + 2)) \ badOne).card := by
          have hs := Finset.card_sdiff_add_card_inter (Finset.range (n + 2)) badOne
          have hi : (Finset.range (n + 2) ∩ badOne).card ≤ badOne.card :=
            Finset.card_le_card Finset.inter_subset_right
          rw [Finset.card_range] at hs
          omega
        have hs2 := Finset.card_sdiff_add_card_inter ((Finset.range (n + 2)) \ badOne) badG
        have hi2 : (((Finset.range (n + 2)) \ badOne) ∩ badG).card ≤ badG.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      let embN : Fin goodNat.card ≃o goodNat := goodNat.orderIsoOfFin rfl
      have hgood_spec : ∀ k : Fin goodNat.card, e (embN k).1 ≠ 1 ∧ e (embN k).1 ≠ g := by
        intro k
        have hk := (embN k).2
        simp only [goodNat, badOne, badG, Finset.mem_sdiff, Finset.mem_filter] at hk
        exact ⟨fun h1 ↦ hk.1.2 ⟨hk.1.1, h1⟩, fun hg' ↦ hk.2 ⟨hk.1.1, hg'⟩⟩
      let z : Fin n → G := fun i ↦
        match hval : i.val with
        | 0 => 1
        | 1 => g
        | k + 2 => e (embN ⟨k, by have := i.isLt; omega⟩).1
      have hz_inj : Function.Injective z := by
        intro u v huv
        rcases u with ⟨u, hu⟩
        rcases v with ⟨v, hv⟩
        rcases u with _ | _ | u <;> rcases v with _ | _ | v
        · rfl
        · exact absurd huv (Ne.symm hg1)
        · exact absurd huv.symm (hgood_spec _).1
        · exact absurd huv hg1
        · rfl
        · exact absurd huv.symm (hgood_spec _).2
        · exact absurd huv (hgood_spec _).1
        · exact absurd huv (hgood_spec _).2
        · dsimp only [z] at huv
          have hemb_eq := embN.injective (Subtype.ext (e.injective huv))
          have hval_eq : u = v := congrArg Fin.val hemb_eq
          subst hval_eq; rfl
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hi01 : i0 < i1 := Fin.mk_lt_mk.mpr Nat.zero_lt_one
      have hz0 : z i0 = 1 := rfl
      have hz1 : z i1 = g := rfl
      rcases hK.isSphericalOrder.mem_or_swap hi01 z with hKz | hKzs
      · let w : StrictSphericalCarrier K := ⟨z, hKz, hz_inj⟩
        let q : Q := Quotient.mk'' w
        have horb : w ∈ MulAction.orbit (derivativeSubgroup hK) (Quotient.out q) := by
          have hq : (Quotient.mk'' (Quotient.out q) : Q) = Quotient.mk'' w :=
            Quotient.out_eq q
          exact Quotient.exact hq.symm
        obtain ⟨σ, b, _, hw_eq⟩ := abelian_orbit_form hK horb
        refine Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨q, ⟨(σ i1, σ i0), ?_⟩⟩)
        have h0 := congrFun hw_eq i0
        have h1 := congrFun hw_eq i1
        dsimp only [w] at h0 h1
        rw [hz0] at h0
        rw [hz1] at h1
        calc (Quotient.out q).1 (σ i1) * ((Quotient.out q).1 (σ i0))⁻¹
            = ((Quotient.out q).1 (σ i1) * b) * ((Quotient.out q).1 (σ i0) * b)⁻¹ := by group
          _ = g * 1⁻¹ := by rw [← h1, ← h0]
          _ = g := by simp
      · let w : StrictSphericalCarrier K :=
          ⟨z ∘ Equiv.swap i0 i1, hKzs, hz_inj.comp (Equiv.injective _)⟩
        let q : Q := Quotient.mk'' w
        have horb : w ∈ MulAction.orbit (derivativeSubgroup hK) (Quotient.out q) := by
          have hq : (Quotient.mk'' (Quotient.out q) : Q) = Quotient.mk'' w :=
            Quotient.out_eq q
          exact Quotient.exact hq.symm
        obtain ⟨σ, b, _, hw_eq⟩ := abelian_orbit_form hK horb
        refine Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨q, ⟨(σ i0, σ i1), ?_⟩⟩)
        have h0 := congrFun hw_eq i0
        have h1 := congrFun hw_eq i1
        dsimp only [w, Function.comp_apply] at h0 h1
        rw [Equiv.swap_apply_left, hz1] at h0
        rw [Equiv.swap_apply_right, hz0] at h1
        calc (Quotient.out q).1 (σ i0) * ((Quotient.out q).1 (σ i1))⁻¹
            = ((Quotient.out q).1 (σ i0) * b) * ((Quotient.out q).1 (σ i1) * b)⁻¹ := by group
          _ = g * 1⁻¹ := by rw [← h0, ← h1]
          _ = g := by simp
  exact Set.infinite_univ (hU_fin.subset huniv)

/-- Cardinal form of `Remark \label{rem_sp_perm2}` (`main.tex:299–302`): for an abelian group `G`,
`generationRank hK < ℵ₀` holds if and only if `G` is finite. -/
theorem generationRank_lt_aleph0_iff_finite {G : Type*} [CommGroup G] {n : ℕ} {hn : 2 ≤ n}
    {K : (Fin n → G) → Prop} (hK : IsBiInvariantSphericalOrder hn K) :
    generationRank hK < Cardinal.aleph0 ↔ Finite G := by
  rw [generationRank, Cardinal.lt_aleph0_iff_finite]
  exact finite_orbitQuotient_derivativeSubgroup_iff_finite hK

/-! ### `<`-coordinated relations and spherical closure (`Remark \label{ev_od}`) -/

/-- The **cyclification** $C(x, y, z)$ of a strict linear order `<`:
`x < y ∧ y < z ∨ y < z ∧ z < x ∨ z < x ∧ x < y`. -/
def linearCyclification {X : Type*} [LinearOrder X] (x y z : X) : Prop :=
  (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)

/-- A relation `K₀ : (Fin n → G) → Prop` (for `3 ≤ n`) is **`<`-coordinated** with respect to a
linear order on `G` if `K₀` consists of all strictly increasing $n$-tuples and every left and right
translate `(a₀ * b, ..., a_{n-1} * b)` and `(b * a₀, ..., b * a_{n-1})` of a strictly increasing
tuple satisfies `linearCyclification` on every cyclic triple `(i, (i+1) mod n, (i+2) mod n)`. -/
def IsCycliclyCoordinated {G : Type*} [Group G] [LinearOrder G] {n : ℕ} (_hn : 3 ≤ n)
    (K₀ : (Fin n → G) → Prop) : Prop :=
  (∀ a : Fin n → G, K₀ a ↔ StrictMono a) ∧
  (∀ (a : Fin n → G), StrictMono a → ∀ (b : G) (i : ℕ) (hi : i < n),
    let i₀ : Fin n := ⟨i, hi⟩
    let i₁ : Fin n := ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩
    let i₂ : Fin n := ⟨(i + 2) % n, Nat.mod_lt _ (by omega)⟩
    linearCyclification (a i₀ * b) (a i₁ * b) (a i₂ * b) ∧
    linearCyclification (b * a i₀) (b * a i₁) (b * a i₂))

/-- The **spherical closure** of a `<`-coordinated relation `K₀` on `X`, obtained by closing
`K₀` under even permutations and adjoining all tuples with repeated coordinates
(`Remark \label{ev_od}`). -/
def sphericalClosure {X : Type*} {n : ℕ} (K₀ : (Fin n → X) → Prop) (x : Fin n → X) : Prop :=
  ¬ Function.Injective x ∨ ∃ (a : Fin n → X) (σ : Equiv.Perm (Fin n)),
    K₀ a ∧ Equiv.Perm.sign σ = 1 ∧ x = a ∘ σ

/-- When `K₀` is `<`-coordinated, its spherical closure coincides with `linearSphericalOrder n G`
and is therefore an $n$-spherical order (`Remark \label{ev_od}`). -/
theorem sphericalClosure_eq_linearSphericalOrder {G : Type*} [Group G] [LinearOrder G]
    {n : ℕ} {hn : 3 ≤ n} {K₀ : (Fin n → G) → Prop} (hK₀ : IsCycliclyCoordinated hn K₀) :
    sphericalClosure K₀ = linearSphericalOrder n G := by
  ext x
  simp only [sphericalClosure, linearSphericalOrder_iff]
  refine or_congr_right ?_
  constructor
  · rintro ⟨a, σ, hKa, hσ, rfl⟩
    refine ⟨σ⁻¹, by simp [hσ], ?_⟩
    have heq : (a ∘ σ) ∘ ⇑σ⁻¹ = a := by ext k; simp [Function.comp_apply]
    rw [heq]
    exact (hK₀.1 a).mp hKa
  · rintro ⟨σ, hσ, hm⟩
    refine ⟨x ∘ σ, σ⁻¹, (hK₀.1 (x ∘ σ)).mpr hm, by simp [hσ], ?_⟩
    ext k; simp [Function.comp_apply]

/-- A `<`-coordinated relation `K₀` extends to a bi-invariant $n$-spherical order on `G` if and
only if its spherical closure satisfies the permutation non-collision criterion of
`Theorem \label{th_sp_cr}` (`Remark \label{ev_od}`). -/
theorem isBiInvariantSphericalOrder_sphericalClosure_iff {G : Type*} [Group G] [LinearOrder G]
    {n : ℕ} {hn : 3 ≤ n} {K₀ : (Fin n → G) → Prop} (hK₀ : IsCycliclyCoordinated hn K₀) :
    IsBiInvariantSphericalOrder (by omega : 2 ≤ n) (sphericalClosure K₀) ↔
      (∀ (a : Fin n → G), Function.Injective a → sphericalClosure K₀ a →
        ∀ (b : G) (a' : Fin n → G), sphericalClosure K₀ a' →
        ∀ σ : Equiv.Perm (Fin n), (fun i ↦ a i * b) = a' ∘ σ → Equiv.Perm.sign σ = 1) ∧
      (∀ (a : Fin n → G), Function.Injective a → sphericalClosure K₀ a →
        ∀ (b : G) (a' : Fin n → G), sphericalClosure K₀ a' →
        ∀ σ : Equiv.Perm (Fin n), (fun i ↦ b * a i) = a' ∘ σ → Equiv.Perm.sign σ = 1) := by
  have hord : IsSphericalOrder (by omega : 2 ≤ n) (sphericalClosure K₀) := by
    rw [sphericalClosure_eq_linearSphericalOrder hK₀]
    exact isSphericalOrder_linearSphericalOrder (by omega) G
  exact isBiInvariantSphericalOrder_iff_not_odd_perm (by omega) hord

end Papers.arxiv_2407_13600
