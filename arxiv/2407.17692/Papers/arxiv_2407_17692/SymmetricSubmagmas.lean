module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Arithmetic and
   $k$-maximality of the cyclic free magma", arXiv:2407.17692 (v1),
   https://arxiv.org/abs/2407.17692, DOI: https://doi.org/10.1007/s00012-019-0608-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17692.Submagmas

/-!
# Generator Calculations, Mirror Reflection, and Symmetric Submagmas

This module formalizes generator computations and mirror-symmetric submagma decompositions in
Section 4 (`\label{ExampleMaximalSubmagma}`, lines 522–561) of Carles Cardó, *Arithmetic and
$k$-maximality of the cyclic free magma* (`arXiv:2407.17692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17692.FreeAddMagma.minGenSet_principalSubmagma`,
  `FreeAddMagma.not_galoisConnection_closure_minGenSet`,
  `FreeAddMagma.minGenSet_maximalProperSubmagma`,
  `FreeAddMagma.minGenSet_divisorLongitudinal`,
  `FreeAddMagma.submagmaRank_closure_pair_eq_two_iff`
- `Papers.arxiv_2407_17692.FreeAddMagma.mirror`,
  `Papers.arxiv_2407_17692.FreeAddMagma.mirrorSubmagma`,
  `Papers.arxiv_2407_17692.FreeAddMagma.IsSymmetricSubmagma`,
  `Papers.arxiv_2407_17692.FreeAddMagma.IsStronglySymmetricSubmagma`,
  `FreeAddMagma.IsSymmetricSubmagma.exists_disjoint_sup_stronglySymmetric`,
  `FreeAddMagma.not_even_rank_in_symmetric_decomposition`,
  `FreeAddMagma.even_ncard_minGenSet_iff_even_nonDyadic_fixed`

## Source correspondence

- `\label{SubmagmasAndGenerators}`: `FreeAddMagma.not_galoisConnection_closure_minGenSet`,
  `FreeAddMagma.minGenSet_divisorLongitudinal`, `FreeAddMagma.mirror`,
  `FreeAddMagma.IsSymmetricSubmagma`, `FreeAddMagma.IsStronglySymmetricSubmagma`,
  `FreeAddMagma.IsSymmetricSubmagma.exists_disjoint_sup_stronglySymmetric`,
  `FreeAddMagma.submagmaRank_closure_pair_eq_two_iff`.
- `\label{ExampleMaximalSubmagma}`: `FreeAddMagma.minGenSet_maximalProperSubmagma`,
  `FreeAddMagma.submagmaRank_maximalProperSubmagma`.

## Formalization Notes

- **Galois connection criterion (Lemma 4.5, line 513, `arXiv:2407.17692v1`)**:
  `minGenSet` is neither monotone nor antitone (`not_monotone_minGenSet`, `not_antitone_minGenSet`),
  and $2\mathbb{M} \subseteq \langle \{1\} \rangle$ fails $\mathcal{G}(2\mathbb{M})
  \subseteq \{1\}$ (`not_galoisConnection_closure_minGenSet`); the valid equivalence is
  $S \le \langle A \rangle \iff \mathcal{G}(S) \subseteq \langle A \rangle$.
- **Modular generator boundary $\alpha = 1$ (Example 4.8, line 531, `arXiv:2407.17692v1`)**:
  At $\alpha = 1$, $\mathcal{G}(\ell^{-1}(1\mathbb{N})) = \{1\}$ while the printed
  union over $1 \nmid p, 1 \nmid q$ is empty (`minGenSet_divisorLongitudinal_one_ne`);
  `minGenSet_divisorLongitudinal` proves the formula for $2 \le \alpha$.
- **Symmetric decomposition rank parity (Example 4.9, lines 550–554, `arXiv:2407.17692v1`)**:
  Non-dyadic mirror-fixed generators such as $3_- + 3_+$ yield odd-rank $S$
  (`not_even_rank_in_symmetric_decomposition`); `even_ncard_minGenSet_iff_even_nonDyadic_fixed`
  gives the exact parity characterization.
-/

@[expose] public section

open scoped Pointwise Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

namespace FreeAddMagma
open _root_.FreeAddMagma

/-! ### Part 5: Generating sets of principal, maximal, modular, and 2-generated submagmas -/

/-- The minimal generating set of `principalSubmagma a` is `{a}`. -/
@[simp] theorem minGenSet_principalSubmagma (a : FreeAddMagma Unit) :
    minGenSet (principalSubmagma a) = {a} := by
  rw [principalSubmagma_eq_closure]
  exact minGenSet_closure_of_isMinGeneratingSet (AddSubsemigroup.isMinGeneratingSet_singleton a)

/-- Counterexample to $S \subseteq \langle A \rangle \iff \mathcal{G}(S) \subseteq A$. -/
theorem not_galoisConnection_closure_minGenSet :
    ¬ (principalSubmagma two ≤ AddSubsemigroup.closure ({1} : Set (FreeAddMagma Unit)) ↔
        minGenSet (principalSubmagma two) ⊆ {1}) := by
  rw [← principalSubmagma_eq_closure, principalSubmagma_one, minGenSet_principalSubmagma]
  simp only [le_top, true_iff, Set.singleton_subset_iff, Set.mem_singleton_iff]
  exact add_ne_one 1 1

/-- `minGenSet` is not monotone on `AddSubsemigroup (FreeAddMagma Unit)`. -/
theorem not_monotone_minGenSet : ¬ Monotone (minGenSet (X := Unit)) := fun hmono ↦ by
  have hsub := hmono (le_top : principalSubmagma two ≤ ⊤) (by simp : two ∈ _)
  rw [minGenSet_top] at hsub; rcases hsub with ⟨_, hu⟩; exact one_ne_add 1 1 hu

/-- `minGenSet` is not antitone on `AddSubsemigroup (FreeAddMagma Unit)`. -/
theorem not_antitone_minGenSet : ¬ Antitone (minGenSet (X := Unit)) := fun hanti ↦ by
  have hsub := hanti (bot_le : ⊥ ≤ principalSubmagma two) (by simp : two ∈ _); simp at hsub

/-- Every principal submagma $a\mathbb{M}$ has rank `1`. -/
@[simp] theorem submagmaRank_principalSubmagma (a : FreeAddMagma Unit) :
    submagmaRank (principalSubmagma a) = 1 := by simp [submagmaRank_def]

/-- A submagma of `FreeAddMagma Unit` has rank `1` iff it equals `principalSubmagma a`. -/
theorem submagmaRank_eq_one_iff {S : AddSubsemigroup (FreeAddMagma Unit)} :
    submagmaRank S = 1 ↔ ∃ a, S = principalSubmagma a := by
  rw [submagmaRank_def, Set.encard_eq_one]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, hS⟩ ↦ ⟨a, hS ▸ minGenSet_principalSubmagma a⟩⟩
  rw [← closure_minGenSet S, ha, principalSubmagma_eq_closure]

/-- Pointwise characterization of $\mathcal{G}(\mathbb{M} \setminus \{1\})$. -/
theorem mem_minGenSet_maximalProperSubmagma_iff {z : FreeAddMagma Unit} :
    z ∈ minGenSet maximalProperSubmagma ↔
      (∃ y : FreeAddMagma Unit, z = 1 + y) ∨ ∃ x : FreeAddMagma Unit, z = x + 1 := by
  rw [mem_minGenSet_iff]
  refine ⟨fun ⟨hz, hind⟩ ↦ ?_, ?_⟩
  · rcases eq_one_or_exists_add z with rfl | ⟨x, y, rfl⟩
    · exact (hz rfl).elim
    · by_cases hx1 : x = 1
      · exact Or.inl ⟨y, hx1 ▸ rfl⟩
      · by_cases hy1 : y = 1
        · exact Or.inr ⟨x, hy1 ▸ rfl⟩
        · exact (hind x hx1 y hy1 rfl).elim
  · rintro (⟨y, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨add_ne_one 1 y, fun _ ha _ _ heq ↦ ha (add_inj.mp heq.symm).1⟩
    · exact ⟨add_ne_one x 1, fun _ _ _ hb heq ↦ hb (add_inj.mp heq.symm).2⟩

/-- $\mathcal{G}(\mathbb{M} \setminus \{1\}) = (1 + \mathbb{M}) \cup (\mathbb{M} + 1)$. -/
theorem minGenSet_maximalProperSubmagma :
    minGenSet maximalProperSubmagma =
      (({1} : Set (FreeAddMagma Unit)) + Set.univ) ∪
        (Set.univ + ({1} : Set (FreeAddMagma Unit))) := by
  ext z
  simp only [mem_minGenSet_maximalProperSubmagma_iff, Set.mem_union, Set.mem_add,
    Set.mem_singleton_iff, Set.mem_univ, true_and, exists_eq_left]
  exact ⟨fun h ↦ h.imp (fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩) (fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩),
    fun h ↦ h.imp (fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩) (fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩)⟩

/-- `maximalProperSubmagma` has infinite rank (`⊤ : ℕ∞`). -/
@[simp] theorem submagmaRank_maximalProperSubmagma : submagmaRank maximalProperSubmagma = ⊤ := by
  rw [submagmaRank_def, Set.encard_eq_top_iff]
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 1 + leftComb (n + 1))
    (fun m n h ↦ ?_) (fun _ ↦ mem_minGenSet_maximalProperSubmagma_iff.mpr (Or.inl ⟨_, rfl⟩))
  have hlen := congrArg length (add_inj.mp h).2
  rw [length_leftComb (Nat.succ_pos m), length_leftComb (Nat.succ_pos n)] at hlen; omega

/-- Pointwise characterization of $\mathcal{G}(\ell^{-1}(\alpha\mathbb{N}))$ for `2 ≤ α`. -/
theorem mem_minGenSet_divisorLongitudinal_iff {α : ℕ} (hα : 2 ≤ α) {z : FreeAddMagma Unit} :
    z ∈ minGenSet (divisorLongitudinal α) ↔
      ∃ x y : FreeAddMagma Unit,
        z = x + y ∧ α ∣ x.length + y.length ∧ ¬ α ∣ x.length ∧ ¬ α ∣ y.length := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨hzmem, hind⟩ := mem_minGenSet_iff.mp hz
    rcases eq_one_or_exists_add z with rfl | ⟨x, y, rfl⟩
    · simp only [mem_divisorLongitudinal_iff, length_one, Nat.dvd_one] at hzmem; omega
    · rw [mem_divisorLongitudinal_iff, length_add] at hzmem
      have hnot : ¬ (α ∣ x.length ∧ α ∣ y.length) := fun ⟨hx, hy⟩ ↦ hind x hx y hy rfl
      exact ⟨x, y, rfl, hzmem, fun hx ↦ hnot ⟨hx, (Nat.dvd_add_right hx).mp hzmem⟩,
        fun hy ↦ hnot ⟨(Nat.dvd_add_left hy).mp hzmem, hy⟩⟩
  · rintro ⟨x, y, rfl, hdvd, hnx, _⟩
    exact mem_minGenSet_iff.mpr ⟨hdvd, fun _ ha _ _ heq ↦ hnx ((add_inj.mp heq).1 ▸ ha)⟩

/-- Slice decomposition of $\mathcal{G}(\ell^{-1}(\alpha\mathbb{N}))$ for `2 ≤ α`. -/
theorem minGenSet_divisorLongitudinal {α : ℕ} (hα : 2 ≤ α) :
    minGenSet (divisorLongitudinal α) =
      ⋃ (p : ℕ) (q : ℕ) (_ : α ∣ p + q ∧ ¬ α ∣ p ∧ ¬ α ∣ q),
        lengthSlice Set.univ p + lengthSlice Set.univ q := by
  ext z
  rw [mem_minGenSet_divisorLongitudinal_iff hα]
  simp only [Set.mem_iUnion, Set.mem_add, mem_lengthSlice_iff, Set.mem_univ, true_and]
  exact ⟨fun ⟨x, y, hxy, hd, hx, hy⟩ ↦
      ⟨x.length, y.length, ⟨hd, hx, hy⟩, x, rfl, y, rfl, hxy.symm⟩,
    fun ⟨_, _, ⟨hd, hp, hq⟩, x, hxp, y, hyq, hxy⟩ ↦
      ⟨x, y, hxy.symm, by rw [hxp, hyq]; exact ⟨hd, hp, hq⟩⟩⟩

/-- Boundary discrepancy at `α = 1` for `minGenSet (divisorLongitudinal α)`. -/
theorem minGenSet_divisorLongitudinal_one_ne :
    minGenSet (divisorLongitudinal 1) ≠
      ⋃ (p : ℕ) (q : ℕ) (_ : 1 ∣ p + q ∧ ¬ 1 ∣ p ∧ ¬ 1 ∣ q),
        lengthSlice Set.univ p + lengthSlice Set.univ q := by
  have hd1 : divisorLongitudinal 1 = ⊤ := SetLike.ext fun _ ↦ by simp
  rw [hd1]; intro h
  have h1 : (1 : FreeAddMagma Unit) ∈ minGenSet (⊤ : AddSubsemigroup (FreeAddMagma Unit)) := by
    rw [minGenSet_top]; exact ⟨(), rfl⟩
  rw [h] at h1; simp at h1

private theorem closure_pair_eq_principalSubmagma_of_dvd {a b : FreeAddMagma Unit} (h : a ∣ b) :
    AddSubsemigroup.closure ({a, b} : Set (FreeAddMagma Unit)) = principalSubmagma a := by
  rcases h with ⟨x, rfl⟩; rw [principalSubmagma_eq_closure]
  refine le_antisymm (AddSubsemigroup.closure_le.mpr ?_)
    (AddSubsemigroup.closure_mono (Set.singleton_subset_iff.mpr (Or.inl rfl)))
  rintro _ (rfl | rfl)
  · exact AddSubsemigroup.subset_closure rfl
  · exact mul_mem_right (AddSubsemigroup.subset_closure rfl) x

/-- Rank-2 criterion: $\mathrm{rk}(\langle a, b \rangle) = 2$ iff `¬ a ∣ b` and `¬ b ∣ a`. -/
theorem submagmaRank_closure_pair_eq_two_iff {a b : FreeAddMagma Unit} :
    submagmaRank (AddSubsemigroup.closure {a, b}) = 2 ↔ ¬ a ∣ b ∧ ¬ b ∣ a := by
  refine ⟨fun hrk ↦ ⟨fun hab ↦ ?_, fun hba ↦ ?_⟩, fun ⟨hab, hba⟩ ↦ ?_⟩
  · rw [closure_pair_eq_principalSubmagma_of_dvd hab, submagmaRank_principalSubmagma] at hrk
    exact absurd hrk (by decide)
  · rw [Set.pair_comm, closure_pair_eq_principalSubmagma_of_dvd hba,
      submagmaRank_principalSubmagma] at hrk
    exact absurd hrk (by decide)
  · have hne : a ≠ b := fun h ↦ hab (h ▸ dvd_rfl)
    have hpair : ∀ {u v : FreeAddMagma Unit}, u ≠ v → ({u, v} : Set _) \ {u} = {v} := fun huv ↦
      Set.ext fun _ ↦ ⟨fun hw ↦ hw.1.resolve_left hw.2, fun h ↦ ⟨Or.inr h, h ▸ huv.symm⟩⟩
    have hmin : AddSubsemigroup.IsMinGeneratingSet ({a, b} : Set (FreeAddMagma Unit)) := by
      rw [AddSubsemigroup.isMinGeneratingSet_iff_forall_notMem_closure_diff]
      rintro z (rfl | rfl) hz
      · rw [hpair hne, ← principalSubmagma_eq_closure] at hz
        exact hba (mem_principalSubmagma_iff.mp hz)
      · rw [Set.pair_comm, hpair hne.symm, ← principalSubmagma_eq_closure] at hz
        exact hab (mem_principalSubmagma_iff.mp hz)
    rw [submagmaRank_def, minGenSet_closure_of_isMinGeneratingSet hmin, Set.encard_pair hne]

/-! ### Part 6: Mirror reflection, symmetric and strongly symmetric submagmas -/

/-- Mirror reflection $\overline{x}$ on `FreeAddMagma Unit`, with $\overline{1} = 1$ and
$\overline{x + y} = \overline{y} + \overline{x}$. -/
def mirror : FreeAddMagma Unit → FreeAddMagma Unit
  | of _ => 1
  | x + y => mirror y + mirror x
@[simp] theorem mirror_one : mirror 1 = 1 := rfl
@[simp, grind =] theorem mirror_add (x y : FreeAddMagma Unit) :
    mirror (x + y) = mirror y + mirror x := rfl

/-- `mirror` is an involution: $\overline{\overline{x}} = x$. -/
@[simp, grind =] theorem mirror_mirror (x : FreeAddMagma Unit) : mirror (mirror x) = x := by
  induction x with | ih1 _ => rfl | ih2 _ _ iha ihb => rw [mirror_add, mirror_add, iha, ihb]
theorem involutive_mirror : Function.Involutive mirror := mirror_mirror
@[simp, grind =] theorem length_mirror (x : FreeAddMagma Unit) :
    (mirror x).length = x.length := by
  induction x with
  | ih1 _ => rfl
  | ih2 _ _ iha ihb => rw [mirror_add, length_add, length_add, iha, ihb, Nat.add_comm]

/-- Mirror reflection interchanges left-comb and right-comb trees: $\overline{n_-} = n_+$. -/
@[simp] theorem mirror_leftComb (n : ℕ) : mirror (leftComb n) = rightComb n := by
  induction n with
  | zero => rfl
  | succ m ihm =>
    cases m with
    | zero => rfl
    | succ _ => rw [leftComb_add_two, mirror_add, mirror_one, ihm, rightComb_add_two]
@[simp] theorem mirror_rightComb (n : ℕ) : mirror (rightComb n) = leftComb n := by
  rw [← mirror_leftComb, mirror_mirror]

/-- Every dyadic tree $2^k$ is fixed by `mirror`. -/
@[simp] theorem mirror_dyadicTree (k : ℕ) : mirror (dyadicTree k) = dyadicTree k := by
  induction k with | zero => rfl | succ _ ih => rw [dyadicTree_succ, mirror_add, ih]

/-- Mirror reflection is multiplicative: $\overline{x y} = \overline{x}\,\overline{y}$. -/
@[simp, grind =] theorem mirror_mul (x y : FreeAddMagma Unit) :
    mirror (x * y) = mirror x * mirror y := by
  induction y with
  | ih1 _ => rw [of_unit_eq_one, mul_one, mirror_one, mul_one]
  | ih2 _ _ iha ihb => rw [mul_add, mirror_add, mirror_add, iha, ihb, mul_add]

/-- Every additive antimorphism `f (x + y) = f y + f x` has the form `f x = a * mirror x`. -/
theorem forall_map_add_swap_iff {f : FreeAddMagma Unit → FreeAddMagma Unit} :
    (∀ x y : FreeAddMagma Unit, f (x + y) = f y + f x) ↔
      ∃ a : FreeAddMagma Unit, ∀ x : FreeAddMagma Unit, f x = a * mirror x := by
  refine ⟨fun hf ↦ ⟨f 1, fun x ↦ ?_⟩, fun ⟨a, ha⟩ x y ↦ by rw [ha, ha, ha, mirror_add, mul_add]⟩
  let g : FreeAddMagma Unit →ₙ+ FreeAddMagma Unit :=
    { toFun := fun z ↦ f (mirror z), map_add' := fun u v ↦ by rw [mirror_add, hf] }
  simpa [g] using addHom_apply_eq_mul g (mirror x)

/-- Mirror image $\overline{S}$ of a submagma `S` of `FreeAddMagma Unit`. -/
def mirrorSubmagma (S : AddSubsemigroup (FreeAddMagma Unit)) :
    AddSubsemigroup (FreeAddMagma Unit) where
  carrier := mirror ⁻¹' (S : Set (FreeAddMagma Unit))
  add_mem' {x y} hx hy := by change mirror (x + y) ∈ S; rw [mirror_add]; exact add_mem hy hx
theorem mirrorSubmagma_def (S : AddSubsemigroup (FreeAddMagma Unit)) :
    (mirrorSubmagma S : Set (FreeAddMagma Unit)) = mirror ⁻¹' (S : Set (FreeAddMagma Unit)) := rfl
@[simp, grind =] theorem mem_mirrorSubmagma_iff {S : AddSubsemigroup (FreeAddMagma Unit)}
    {x : FreeAddMagma Unit} : x ∈ mirrorSubmagma S ↔ mirror x ∈ S := Iff.rfl
@[simp] theorem mirrorSubmagma_mirrorSubmagma (S : AddSubsemigroup (FreeAddMagma Unit)) :
    mirrorSubmagma (mirrorSubmagma S) = S := SetLike.ext fun _ ↦ by simp

/-- `mirrorSubmagma` as an order automorphism of `AddSubsemigroup (FreeAddMagma Unit)`. -/
def mirrorSubmagmaOrderIso :
    AddSubsemigroup (FreeAddMagma Unit) ≃o AddSubsemigroup (FreeAddMagma Unit) where
  toFun := mirrorSubmagma
  invFun := mirrorSubmagma
  left_inv := mirrorSubmagma_mirrorSubmagma
  right_inv := mirrorSubmagma_mirrorSubmagma
  map_rel_iff' := by
    intro S T; refine ⟨fun h x hx ↦ ?_, fun h _ hx ↦ h hx⟩
    have hm : mirror x ∈ mirrorSubmagma S := by simp [hx]
    simpa using h hm

@[simp] theorem mirrorSubmagma_closure (A : Set (FreeAddMagma Unit)) :
    mirrorSubmagma (AddSubsemigroup.closure A) = AddSubsemigroup.closure (mirror '' A) := by
  have hle : ∀ B : Set (FreeAddMagma Unit),
      AddSubsemigroup.closure (mirror '' B) ≤ mirrorSubmagma (AddSubsemigroup.closure B) :=
    fun B ↦ AddSubsemigroup.closure_le.mpr <| by
      rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, mem_mirrorSubmagma_iff, mirror_mirror]
      exact AddSubsemigroup.subset_closure hy
  refine le_antisymm ?_ (hle A)
  have h : mirrorSubmagma (AddSubsemigroup.closure (mirror '' (mirror '' A))) ≤
      mirrorSubmagma (mirrorSubmagma (AddSubsemigroup.closure (mirror '' A))) :=
    mirrorSubmagmaOrderIso.monotone (hle (mirror '' A))
  rwa [mirrorSubmagma_mirrorSubmagma, Set.image_image,
    show (fun x ↦ mirror (mirror x)) = id from funext mirror_mirror, Set.image_id] at h

@[simp] theorem mirrorSubmagma_sup (S T : AddSubsemigroup (FreeAddMagma Unit)) :
    mirrorSubmagma (S ⊔ T) = mirrorSubmagma S ⊔ mirrorSubmagma T :=
  mirrorSubmagmaOrderIso.map_sup S T
@[simp] theorem mirrorSubmagma_inf (S T : AddSubsemigroup (FreeAddMagma Unit)) :
    mirrorSubmagma (S ⊓ T) = mirrorSubmagma S ⊓ mirrorSubmagma T :=
  mirrorSubmagmaOrderIso.map_inf S T

/-- $\mathcal{G}(\overline{S}) = \overline{\mathcal{G}(S)}$. -/
theorem minGenSet_mirrorSubmagma (S : AddSubsemigroup (FreeAddMagma Unit)) :
    minGenSet (mirrorSubmagma S) = mirror '' minGenSet S := by
  ext x; simp only [mem_minGenSet_iff, mem_mirrorSubmagma_iff, Set.mem_image]
  refine ⟨fun ⟨hx, hind⟩ ↦ ⟨mirror x, ⟨hx, fun a ha b hb heq ↦ ?_⟩, mirror_mirror x⟩,
    fun ⟨y, ⟨hy, hind⟩, hyx⟩ ↦ ?_⟩
  · refine hind (mirror b) (by simpa using hb) (mirror a) (by simpa using ha) ?_
    simpa [mirror_add] using congrArg mirror heq
  · subst hyx; refine ⟨by simpa using hy, fun a ha b hb heq ↦ hind (mirror b) hb (mirror a) ha ?_⟩
    simpa [mirror_add] using congrArg mirror heq

/-- Mirror reflection preserves submagma rank: $\mathrm{rk}(\overline{S}) = \mathrm{rk}(S)$. -/
@[simp] theorem submagmaRank_mirrorSubmagma (S : AddSubsemigroup (FreeAddMagma Unit)) :
    submagmaRank (mirrorSubmagma S) = submagmaRank S := by
  rw [submagmaRank_def, minGenSet_mirrorSubmagma, involutive_mirror.injective.encard_image,
    ← submagmaRank_def]

/-- A submagma `S` of `FreeAddMagma Unit` is symmetric if $\overline{S} = S$. -/
def IsSymmetricSubmagma (S : AddSubsemigroup (FreeAddMagma Unit)) : Prop := mirrorSubmagma S = S
theorem isSymmetricSubmagma_def (S : AddSubsemigroup (FreeAddMagma Unit)) :
    IsSymmetricSubmagma S = (mirrorSubmagma S = S) := rfl
@[simp, grind =] theorem isSymmetricSubmagma_iff {S : AddSubsemigroup (FreeAddMagma Unit)} :
    IsSymmetricSubmagma S ↔ ∀ x ∈ S, mirror x ∈ S := by
  rw [IsSymmetricSubmagma]
  refine ⟨fun h x hx ↦ mem_mirrorSubmagma_iff.mp (h.symm ▸ hx), fun h ↦ le_antisymm ?_ h⟩
  intro x hx; simpa using h (mirror x) (mem_mirrorSubmagma_iff.mp hx)

/-- Symmetric submagmas are closed under `⊔`. -/
theorem IsSymmetricSubmagma.sup {S T : AddSubsemigroup (FreeAddMagma Unit)}
    (hS : IsSymmetricSubmagma S) (hT : IsSymmetricSubmagma T) :
    IsSymmetricSubmagma (S ⊔ T) := by rw [IsSymmetricSubmagma, mirrorSubmagma_sup, hS, hT]

/-- Symmetric submagmas are closed under `⊓`. -/
theorem IsSymmetricSubmagma.inf {S T : AddSubsemigroup (FreeAddMagma Unit)}
    (hS : IsSymmetricSubmagma S) (hT : IsSymmetricSubmagma T) :
    IsSymmetricSubmagma (S ⊓ T) := by rw [IsSymmetricSubmagma, mirrorSubmagma_inf, hS, hT]

/-- Symmetric submagmas are closed under arbitrary suprema `sSup`. -/
theorem IsSymmetricSubmagma.sSup {𝒜 : Set (AddSubsemigroup (FreeAddMagma Unit))}
    (h𝒜 : ∀ S ∈ 𝒜, IsSymmetricSubmagma S) : IsSymmetricSubmagma (SupSet.sSup 𝒜) := by
  have hle : SupSet.sSup 𝒜 ≤ mirrorSubmagma (SupSet.sSup 𝒜) := sSup_le fun S hS ↦ by
    have hm : mirrorSubmagma S ≤ mirrorSubmagma (SupSet.sSup 𝒜) :=
      mirrorSubmagmaOrderIso.monotone (le_sSup hS)
    rwa [h𝒜 S hS] at hm
  have hge : mirrorSubmagma (SupSet.sSup 𝒜) ≤ mirrorSubmagma (mirrorSubmagma (SupSet.sSup 𝒜)) :=
    mirrorSubmagmaOrderIso.monotone hle
  rw [mirrorSubmagma_mirrorSubmagma] at hge
  exact le_antisymm hge hle

/-- Symmetric submagmas are closed under arbitrary infima `sInf`. -/
theorem IsSymmetricSubmagma.sInf {𝒜 : Set (AddSubsemigroup (FreeAddMagma Unit))}
    (h𝒜 : ∀ S ∈ 𝒜, IsSymmetricSubmagma S) : IsSymmetricSubmagma (InfSet.sInf 𝒜) := by
  have hle : mirrorSubmagma (InfSet.sInf 𝒜) ≤ InfSet.sInf 𝒜 := le_sInf fun S hS ↦ by
    have hm : mirrorSubmagma (InfSet.sInf 𝒜) ≤ mirrorSubmagma S :=
      mirrorSubmagmaOrderIso.monotone (sInf_le hS)
    rwa [h𝒜 S hS] at hm
  have hge : mirrorSubmagma (mirrorSubmagma (InfSet.sInf 𝒜)) ≤ mirrorSubmagma (InfSet.sInf 𝒜) :=
    mirrorSubmagmaOrderIso.monotone hle
  rw [mirrorSubmagma_mirrorSubmagma] at hge
  exact le_antisymm hle hge

/-- `N` is symmetric iff $N = M \vee \overline{M}$ for some submagma `M`. -/
theorem isSymmetricSubmagma_iff_exists_sup_mirrorSubmagma
    {N : AddSubsemigroup (FreeAddMagma Unit)} :
    IsSymmetricSubmagma N ↔ ∃ M, N = M ⊔ mirrorSubmagma M :=
  ⟨fun hN ↦ ⟨N, by rw [hN, sup_idem]⟩, fun ⟨M, hM⟩ ↦ by
    rw [hM, IsSymmetricSubmagma, mirrorSubmagma_sup, mirrorSubmagma_mirrorSubmagma, sup_comm]⟩

/-- A submagma `T` is strongly symmetric if it is a join of dyadic submagmas $2^n \mathbb{M}$. -/
def IsStronglySymmetricSubmagma (T : AddSubsemigroup (FreeAddMagma Unit)) : Prop :=
  ∃ K : Set ℕ, T = ⨆ n ∈ K, principalSubmagma (two ^ n)

theorem isStronglySymmetricSubmagma_def (T : AddSubsemigroup (FreeAddMagma Unit)) :
    IsStronglySymmetricSubmagma T = ∃ K : Set ℕ, T = ⨆ n ∈ K, principalSubmagma (two ^ n) := rfl

/-- `T` is strongly symmetric iff `T = ⊥` or `T = principalSubmagma (two ^ m)` for some `m`. -/
theorem isStronglySymmetricSubmagma_iff_eq_bot_or_exists_two_pow
    {T : AddSubsemigroup (FreeAddMagma Unit)} :
    IsStronglySymmetricSubmagma T ↔ T = ⊥ ∨ ∃ m : ℕ, T = principalSubmagma (two ^ m) := by
  refine ⟨fun ⟨K, hK⟩ ↦ ?_, fun h ↦ h.elim (fun h0 ↦ ⟨∅, by simp [h0]⟩)
    fun ⟨m, hm⟩ ↦ ⟨{m}, by simp [hm]⟩⟩
  by_cases hne : K.Nonempty
  · classical
    let m := Nat.find hne
    have hmle : principalSubmagma (two ^ m) ≤ ⨆ n ∈ K, principalSubmagma (two ^ n) :=
      le_iSup₂ (f := fun n _ ↦ principalSubmagma (two ^ n)) m (Nat.find_spec hne)
    refine Or.inr ⟨m, hK.trans (le_antisymm (iSup₂_le fun n hnK _ hx ↦ ?_) hmle)⟩
    rw [mem_principalSubmagma_iff] at hx ⊢
    exact (pow_dvd_pow two (Nat.find_min' hne hnK)).trans hx
  · rw [Set.not_nonempty_iff_eq_empty] at hne; exact Or.inl (by simp [hK, hne])

/-- Every strongly symmetric submagma is symmetric. -/
theorem IsStronglySymmetricSubmagma.isSymmetricSubmagma {T : AddSubsemigroup (FreeAddMagma Unit)}
    (hT : IsStronglySymmetricSubmagma T) : IsSymmetricSubmagma T := by
  rcases isStronglySymmetricSubmagma_iff_eq_bot_or_exists_two_pow.mp hT with rfl | ⟨m, rfl⟩
  · exact isSymmetricSubmagma_iff.mpr fun _ hx ↦ (AddSubsemigroup.notMem_bot hx).elim
  · rw [principalSubmagma_eq_closure, IsSymmetricSubmagma, mirrorSubmagma_closure,
      Set.image_singleton, two_pow_eq_dyadicTree, mirror_dyadicTree]

private theorem two_pow_mem_iff_exists_le_mem_minGenSet {S : AddSubsemigroup (FreeAddMagma Unit)}
    {n : ℕ} :
    (two : FreeAddMagma Unit) ^ n ∈ S ↔
      ∃ k ≤ n, (two : FreeAddMagma Unit) ^ k ∈ minGenSet S := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.le_zero, exists_eq_left, mem_minGenSet_iff]
    exact ⟨fun h1 ↦ ⟨h1, fun a _ b _ ↦ one_ne_add a b⟩, fun h ↦ h.1⟩
  | succ m ih =>
    have hsucc : (two : FreeAddMagma Unit) ^ (m + 1) = two ^ m + two ^ m := by
      rw [two_pow_eq_dyadicTree, dyadicTree_succ, ← two_pow_eq_dyadicTree]
    rw [hsucc, add_mem_iff_mem_and_mem_or_mem_minGenSet, and_self, ← hsucc, ih]
    refine ⟨?_, fun ⟨k, hk, hkm⟩ ↦ ?_⟩
    · rintro (⟨k, hk, hkm⟩ | hmin)
      · exact ⟨k, Nat.le_succ_of_le hk, hkm⟩
      · exact ⟨m + 1, le_rfl, hmin⟩
    · rcases Nat.of_le_succ hk with hle | rfl
      · exact Or.inl ⟨k, hle, hkm⟩
      · exact Or.inr hkm

private theorem mirror_mem_minGenSet_of_isSymmetricSubmagma
    {N : AddSubsemigroup (FreeAddMagma Unit)} (hN : IsSymmetricSubmagma N) {x : FreeAddMagma Unit}
    (hx : x ∈ minGenSet N) : mirror x ∈ minGenSet N := by
  have h := minGenSet_mirrorSubmagma N; rw [hN] at h; exact h ▸ ⟨x, hx, rfl⟩

/-- Canonical decomposition of any symmetric submagma `N`: `N = S ⊔ T` with `S ⊓ T = ⊥`, `T`
strongly symmetric, and `S` symmetric containing no nonempty strongly symmetric submagma. -/
theorem IsSymmetricSubmagma.exists_disjoint_sup_stronglySymmetric
    {N : AddSubsemigroup (FreeAddMagma Unit)} (hN : IsSymmetricSubmagma N) :
    ∃ S T : AddSubsemigroup (FreeAddMagma Unit),
      N = S ⊔ T ∧ S ⊓ T = ⊥ ∧ IsStronglySymmetricSubmagma T ∧ IsSymmetricSubmagma S ∧
        ∀ U, IsStronglySymmetricSubmagma U → U ≠ ⊥ → ¬ U ≤ S := by
  let GD : Set (FreeAddMagma Unit) := {g ∈ minGenSet N | ∃ n : ℕ, g = two ^ n}
  let GR : Set (FreeAddMagma Unit) := {g ∈ minGenSet N | ∀ n : ℕ, g ≠ two ^ n}
  let S := AddSubsemigroup.closure GR
  let T := AddSubsemigroup.closure GD
  have hminS : minGenSet S = GR :=
    minGenSet_closure_of_isMinGeneratingSet ((isMinGeneratingSet_minGenSet N).mono fun _ hx ↦ hx.1)
  have hNT : N = S ⊔ T := by
    have hunion : GR ∪ GD = minGenSet N := Set.ext fun g ↦ by
      simp only [GR, GD, Set.mem_union, Set.mem_sep_iff]
      by_cases hd : ∃ n : ℕ, g = two ^ n
      · exact ⟨fun h ↦ h.elim And.left And.left, fun hg ↦ Or.inr ⟨hg, hd⟩⟩
      · push Not at hd; exact ⟨fun h ↦ h.elim And.left And.left, fun hg ↦ Or.inl ⟨hg, hd⟩⟩
    rw [← AddSubsemigroup.closure_union, hunion, closure_minGenSet]
  have hTsym : IsStronglySymmetricSubmagma T := by
    refine ⟨{n : ℕ | (two : FreeAddMagma Unit) ^ n ∈ minGenSet N}, le_antisymm ?_ ?_⟩
    · refine AddSubsemigroup.closure_le.mpr fun g ⟨hgN, n, hn⟩ ↦ ?_
      subst hn
      exact SetLike.mem_coe.mpr <| le_iSup₂ (f := fun k _ ↦ principalSubmagma (two ^ k)) n hgN
        (mem_principalSubmagma_iff.mpr dvd_rfl)
    · refine iSup₂_le fun n hn ↦ ?_
      rw [principalSubmagma_eq_closure]
      exact AddSubsemigroup.closure_mono (Set.singleton_subset_iff.mpr ⟨hn, n, rfl⟩)
  have hSsym : IsSymmetricSubmagma S := by
    rw [IsSymmetricSubmagma, mirrorSubmagma_closure]
    refine congrArg AddSubsemigroup.closure (Set.ext fun x ↦ ?_)
    simp only [Set.mem_image, GR, Set.mem_sep_iff]
    exact ⟨fun ⟨y, ⟨hyN, hyn⟩, hyx⟩ ↦ hyx ▸ ⟨mirror_mem_minGenSet_of_isSymmetricSubmagma hN hyN,
        fun n hn ↦ hyn n (by simpa [two_pow_eq_dyadicTree] using congrArg mirror hn)⟩,
      fun ⟨hxN, hxn⟩ ↦ ⟨mirror x, ⟨mirror_mem_minGenSet_of_isSymmetricSubmagma hN hxN,
        fun n hn ↦ hxn n (by simpa [two_pow_eq_dyadicTree] using congrArg mirror hn)⟩,
        mirror_mirror x⟩⟩
  have hSnoDyad : ∀ n : ℕ, (two : FreeAddMagma Unit) ^ n ∉ S := fun n hn ↦ by
    obtain ⟨k, _, hkS⟩ := two_pow_mem_iff_exists_le_mem_minGenSet.mp hn
    exact (hminS ▸ hkS).2 k rfl
  have hSnoStrong : ∀ U, IsStronglySymmetricSubmagma U → U ≠ ⊥ → ¬ U ≤ S := fun U hU hUne hle ↦ by
    rcases isStronglySymmetricSubmagma_iff_eq_bot_or_exists_two_pow.mp hU with rfl | ⟨m, rfl⟩
    · exact hUne rfl
    · exact hSnoDyad m (hle (mem_principalSubmagma_iff.mpr dvd_rfl))
  have hdisj : S ⊓ T = ⊥ := by
    rcases isStronglySymmetricSubmagma_iff_eq_bot_or_exists_two_pow.mp hTsym with hTbot | ⟨m, hTm⟩
    · rw [hTbot, inf_bot_eq]
    · have hm_min : (two : FreeAddMagma Unit) ^ m ∈ minGenSet N :=
        (minGenSet_closure_subset GD
          (show (two : FreeAddMagma Unit) ^ m ∈ minGenSet T by
            rw [hTm, minGenSet_principalSubmagma]; rfl)).1
      have hGR_not_dvd : ∀ g ∈ GR, ¬ (two : FreeAddMagma Unit) ^ m ∣ g := fun g ⟨hgN, hgn⟩ hdvd ↦ by
        refine (AddSubsemigroup.isMinGeneratingSet_iff_forall_notMem_closure_diff.mp
          (isMinGeneratingSet_minGenSet N)) g hgN ?_
        have hsub : ({(two : FreeAddMagma Unit) ^ m} : Set _) ⊆ minGenSet N \ {g} :=
          Set.singleton_subset_iff.mpr ⟨hm_min, fun heq ↦ hgn m heq.symm⟩
        exact AddSubsemigroup.closure_mono hsub
          (principalSubmagma_eq_closure (two ^ m) ▸ mem_principalSubmagma_iff.mpr hdvd)
      have hS_not_dvd : ∀ w ∈ S, ¬ (two : FreeAddMagma Unit) ^ m ∣ w := by
        intro w hw
        induction hw using AddSubsemigroup.closure_induction with
        | mem g hg => exact hGR_not_dvd g hg
        | add u v hu _ ihu _ =>
          intro hdvd
          rcases dvd_add_iff.mp hdvd with ⟨hdu, _⟩ | heq
          · exact ihu hdu
          · cases m with
            | zero => rw [pow_zero] at heq; exact one_ne_add u v heq
            | succ k =>
              have hk : (two : FreeAddMagma Unit) ^ (k + 1) = two ^ k + two ^ k := by
                rw [two_pow_eq_dyadicTree, dyadicTree_succ, ← two_pow_eq_dyadicTree]
              rw [hk, add_inj] at heq; exact hSnoDyad k (heq.1 ▸ hu)
      rw [eq_bot_iff]; intro w hw
      have hwT : w ∈ T := hw.2; rw [hTm, mem_principalSubmagma_iff] at hwT
      exact (hS_not_dvd w hw.1 hwT).elim
  exact ⟨S, T, hNT, hdisj, hTsym, hSsym, hSnoStrong⟩

private theorem two_pow_mod_three_ne_zero (n : ℕ) : 2 ^ n % 3 ≠ 0 := by
  suffices 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 by omega
  induction n with
  | zero => exact Or.inl rfl
  | succ _ ih => rw [Nat.pow_succ]; omega

/-- Counterexample to evenness of $\mathrm{rk}(S)$ in finite-rank symmetric decompositions:
`N = principalSubmagma (leftComb 3 + rightComb 3)` has `T = ⊥`, `S = N`, and odd rank `1`. -/
theorem not_even_rank_in_symmetric_decomposition :
    let N := principalSubmagma (leftComb 3 + rightComb 3)
    IsSymmetricSubmagma N ∧ submagmaRank N = 1 ∧
      ∀ S T : AddSubsemigroup (FreeAddMagma Unit),
        N = S ⊔ T → IsStronglySymmetricSubmagma T →
          T = ⊥ ∧ S = N ∧ ¬ Even (minGenSet S).ncard := by
  dsimp only
  have hNsym : IsSymmetricSubmagma (principalSubmagma (leftComb 3 + rightComb 3)) := by
    rw [IsSymmetricSubmagma, principalSubmagma_eq_closure, mirrorSubmagma_closure,
      Set.image_singleton, mirror_add, mirror_rightComb, mirror_leftComb]
  refine ⟨hNsym, submagmaRank_principalSubmagma _, fun S T hNT hTsym ↦ ?_⟩
  have hTbot : T = ⊥ := by
    rcases isStronglySymmetricSubmagma_iff_eq_bot_or_exists_two_pow.mp hTsym with rfl | ⟨m, rfl⟩
    · rfl
    · exfalso
      have hmem : (two : FreeAddMagma Unit) ^ m ∈
          principalSubmagma (leftComb 3 + rightComb 3) := by
        rw [hNT]; exact (le_sup_right : principalSubmagma (two ^ m) ≤ _)
          (mem_principalSubmagma_iff.mpr dvd_rfl)
      obtain ⟨_, hk⟩ := length_dvd_length_of_dvd (mem_principalSubmagma_iff.mp hmem)
      rw [length_pow, length_two, length_add, length_leftComb (by omega),
        length_rightComb (by omega)] at hk
      exact two_pow_mod_three_ne_zero m (by omega)
  have hSN : S = principalSubmagma (leftComb 3 + rightComb 3) := by rw [hNT, hTbot, sup_bot_eq]
  refine ⟨hTbot, hSN, ?_⟩; rw [hSN, minGenSet_principalSubmagma, Set.ncard_singleton]; decide

private theorem even_ncard_of_involutive_no_fixed :
    ∀ (n : ℕ) {s : Set (FreeAddMagma Unit)},
      s.Finite → s.ncard = n → (∀ x ∈ s, mirror x ∈ s) → (∀ x ∈ s, mirror x ≠ x) → Even n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hfin hcard hinv hfix
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [Set.ncard_empty] at hcard; exact hcard ▸ Even.zero
    · have hne : x ≠ mirror x := (hfix x hx).symm
      let pair : Set (FreeAddMagma Unit) := {x, mirror x}
      let s' : Set (FreeAddMagma Unit) := s \ pair
      have hpair_sub : pair ⊆ s := fun y hy ↦ hy.elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hinv x hx)
      have hs'_fin : s'.Finite := hfin.sdiff
      have hsum : s'.ncard + 2 = n := by
        have h := Set.ncard_union_eq Set.disjoint_sdiff_left hs'_fin (Set.toFinite pair)
        rw [Set.sdiff_union_of_subset hpair_sub, Set.ncard_pair hne, hcard] at h; exact h.symm
      have hs'_inv : ∀ y ∈ s', mirror y ∈ s' := fun y ⟨hys, hynot⟩ ↦
        ⟨hinv y hys, fun hm ↦ hm.elim (fun h1 ↦ hynot (Or.inr (by simpa using congrArg mirror h1)))
          (fun h2 ↦ hynot (Or.inl (involutive_mirror.injective h2)))⟩
      have heven' := ih s'.ncard (by omega) hs'_fin rfl hs'_inv (fun y hy ↦ hfix y hy.1)
      exact hsum ▸ heven'.add (by decide : Even 2)

/-- Sharp parity characterization for finite-rank symmetric submagmas `N`: `(minGenSet S).ncard` is
even iff the non-dyadic `mirror`-fixed generators of `N` have even cardinality. -/
theorem even_ncard_minGenSet_iff_even_nonDyadic_fixed
    {N : AddSubsemigroup (FreeAddMagma Unit)} (hN : IsSymmetricSubmagma N)
    (hfin : (minGenSet N).Finite) :
    Even (minGenSet (AddSubsemigroup.closure
      {g ∈ minGenSet N | ∀ n : ℕ, g ≠ two ^ n})).ncard ↔
      Even {g ∈ minGenSet N | mirror g = g ∧ ∀ n : ℕ, g ≠ two ^ n}.ncard := by
  let GR : Set (FreeAddMagma Unit) := {g ∈ minGenSet N | ∀ n : ℕ, g ≠ two ^ n}
  let F : Set (FreeAddMagma Unit) := {g ∈ minGenSet N | mirror g = g ∧ ∀ n : ℕ, g ≠ two ^ n}
  let P : Set (FreeAddMagma Unit) := {g ∈ minGenSet N | mirror g ≠ g ∧ ∀ n : ℕ, g ≠ two ^ n}
  have hminS : minGenSet (AddSubsemigroup.closure GR) = GR :=
    minGenSet_closure_of_isMinGeneratingSet ((isMinGeneratingSet_minGenSet N).mono fun _ hx ↦ hx.1)
  have hFfin : F.Finite := hfin.subset fun _ hx ↦ hx.1
  have hPfin : P.Finite := hfin.subset fun _ hx ↦ hx.1
  have hunion : F ∪ P = GR := Set.ext fun g ↦ by
    simp only [F, P, GR, Set.mem_union, Set.mem_sep_iff]
    by_cases hm : mirror g = g
    · exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.2⟩) (fun h2 ↦ ⟨h2.1, h2.2.2⟩),
        fun ⟨hg, hn⟩ ↦ Or.inl ⟨hg, hm, hn⟩⟩
    · exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.2⟩) (fun h2 ↦ ⟨h2.1, h2.2.2⟩),
        fun ⟨hg, hn⟩ ↦ Or.inr ⟨hg, hm, hn⟩⟩
  have hcard : GR.ncard = F.ncard + P.ncard :=
    hunion ▸ Set.ncard_union_eq (Set.disjoint_left.mpr fun _ hxF hxP ↦ hxP.2.1 hxF.2.1) hFfin hPfin
  have hPeven : Even P.ncard :=
    even_ncard_of_involutive_no_fixed P.ncard hPfin rfl
      (fun g ⟨hgN, hgm, hgn⟩ ↦ ⟨mirror_mem_minGenSet_of_isSymmetricSubmagma hN hgN,
        fun hmm ↦ hgm (hmm.symm.trans (mirror_mirror g)),
        fun n hn ↦ hgn n (by simpa [two_pow_eq_dyadicTree] using congrArg mirror hn)⟩)
      (fun _ hg ↦ hg.2.1)
  rw [hminS, hcard, Nat.even_add]; exact ⟨fun h ↦ h.mpr hPeven, fun h ↦ iff_of_true h hPeven⟩


end FreeAddMagma

end Papers.arxiv_2407_17692
