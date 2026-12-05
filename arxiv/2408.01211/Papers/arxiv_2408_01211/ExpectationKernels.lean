module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Yan, "Descents and
   inversions in powers of permutations", arXiv:2408.01211, https://arxiv.org/abs/2408.01211.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Orbit-Preserving Permutation Enumeration Kernels

Internal orbit-counting kernels supporting Section 2 of Stijn Cambie and Jun Yan,
*Descents and inversions in powers of permutations* (`arXiv:2408.01211`). Each kernel counts
permutations $\pi \in \mathfrak{S}_n$ with prescribed cycle lengths and iterate images on two or
three distinct points of $\mathrm{Fin}\ n$.

## Main declarations

* `Papers.«arxiv-2408.01211».card_perm_minimalPeriod_and_pow_eq`: number of
  $\pi \in \mathfrak{S}_n$ with $\mathrm{minimalPeriod}(\pi, i) = \ell$ and $\pi^t(i) = j$
  equals $(n - 2)!$ for $i \neq j$ and $1 \le t < \ell \le n$.
* `Papers.«arxiv-2408.01211».card_perm_not_sameCycle_minimalPeriod`: number of
  $\pi \in \mathfrak{S}_n$ with $i, j$ in distinct cycles of lengths $d_1, d_2$ equals $(n - 2)!$
  for $i \neq j$, $1 \le d_1, d_2$, and $d_1 + d_2 \le n$.
* `Papers.«arxiv-2408.01211».card_perm_not_sameCycle_minimalPeriod_and_pow_eq`: number of
  $\pi \in \mathfrak{S}_n$ with $i$ in a $d$-cycle and $j$ in a disjoint $\ell$-cycle with
  $\pi^t(j) = y$ equals $(n - 3)!$ for pairwise distinct $i, j, y$, $1 \le d$, $1 \le t < \ell$,
  and $d + \ell \le n$.
* `Papers.«arxiv-2408.01211».card_perm_minimalPeriod_and_two_pow_eq`: number of
  $\pi \in \mathfrak{S}_n$ with $\mathrm{minimalPeriod}(\pi, i) = \ell$, $\pi^t(i) = j$, and
  $\pi^{2t}(i) = y$ equals $(n - 3)!$ for pairwise distinct $i, j, y$, $1 \le t < \ell \le n$,
  and $\ell \neq 2t$.

## Source correspondence

- `main.tex` (`arXiv:2408.01211v1`, Section 2, lines 164--221):
  combinatorial orbit-counting building blocks for Lemmas `\label{itoi}`, `\label{itoj}`,
  `\label{ijfixed}`, and `\label{ijexchange}`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01211

open Equiv Equiv.Perm Finset Function

/-! ### Cycle gluing and complement restriction count -/

section CycleGluing

/-- Glue a permutation `π₁` on `S : Finset (Fin n)` with a permutation `π₂` on
`{x // x ∉ S}` into a permutation of `Fin n`. -/
private noncomputable def gluePerm {n : ℕ} (S : Finset (Fin n))
    (π₁ : Perm {x : Fin n // x ∈ S}) (π₂ : Perm {x : Fin n // x ∉ S}) : Perm (Fin n) :=
  Equiv.permCongr (Equiv.sumCompl (fun x : Fin n ↦ x ∈ S)) (π₁.sumCongr π₂)

private lemma gluePerm_apply_mem {n : ℕ} (S : Finset (Fin n))
    (π₁ : Perm {x : Fin n // x ∈ S}) (π₂ : Perm {x : Fin n // x ∉ S})
    {x : Fin n} (hx : x ∈ S) :
    gluePerm S π₁ π₂ x = (π₁ ⟨x, hx⟩).1 := by
  simp [gluePerm, hx]

private lemma gluePerm_apply_notMem {n : ℕ} (S : Finset (Fin n))
    (π₁ : Perm {x : Fin n // x ∈ S}) (π₂ : Perm {x : Fin n // x ∉ S})
    {x : Fin n} (hx : x ∉ S) :
    gluePerm S π₁ π₂ x = (π₂ ⟨x, hx⟩).1 := by
  simp [gluePerm, hx]

/-- The number of permutations `π : Perm (Fin n)` restricting to a given permutation `π₁` on
`S : Finset (Fin n)` (`S.card = M`) equals `(n - M)!`. -/
private theorem card_perm_restrict_eq {n M : ℕ} (S : Finset (Fin n)) (hS : S.card = M)
    (π₁ : Perm {x : Fin n // x ∈ S}) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦
      ∀ x (hx : x ∈ S), π x = (π₁ ⟨x, hx⟩).1).card = (n - M).factorial := by
  have hbij : (Finset.univ.filter fun π : Perm (Fin n) ↦
      ∀ x (hx : x ∈ S), π x = (π₁ ⟨x, hx⟩).1).card =
      (Finset.univ : Finset (Perm {x : Fin n // x ∉ S})).card := by
    refine Eq.symm (Finset.card_bij (fun π₂ _ ↦ gluePerm S π₁ π₂) ?_ ?_ ?_)
    · intro π₂ _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun x hx ↦ gluePerm_apply_mem S π₁ π₂ hx⟩
    · intro π₂ _ π₂' _ heq
      ext z
      have h := Equiv.congr_fun heq z.1
      rw [gluePerm_apply_notMem S π₁ π₂ z.2, gluePerm_apply_notMem S π₁ π₂' z.2] at h
      exact congrArg Fin.val h
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      have hclosed : ∀ x ∈ S, π x ∈ S := by
        intro x hx; rw [hπ.2 x hx]; exact (π₁ ⟨x, hx⟩).2
      have himg : S.image π = S :=
        Finset.eq_of_subset_of_card_le
          (fun y hy ↦ by rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩; exact hclosed z hz)
          (by rw [Finset.card_image_of_injective _ π.injective])
      have hcompl : ∀ x ∉ S, π x ∉ S := by
        intro x hx hmem
        rw [← himg] at hmem
        rcases Finset.mem_image.mp hmem with ⟨z, hz, hzx⟩
        exact hx (π.injective hzx ▸ hz)
      let π₂ : Perm {x : Fin n // x ∉ S} :=
        { toFun := fun z ↦ ⟨π z.1, hcompl z.1 z.2⟩
          invFun := fun z ↦ ⟨π.symm z.1, fun hmem ↦ z.2 (by
            have := hclosed (π.symm z.1) hmem; simpa using this)⟩
          left_inv := fun z ↦ Subtype.ext (π.symm_apply_apply z.1)
          right_inv := fun z ↦ Subtype.ext (π.apply_symm_apply z.1) }
      refine ⟨π₂, Finset.mem_univ _, ?_⟩
      ext x
      by_cases hx : x ∈ S
      · rw [gluePerm_apply_mem S π₁ π₂ hx, hπ.2 x hx]
      · rw [gluePerm_apply_notMem S π₁ π₂ hx]; rfl
  have hcard_compl : Fintype.card {x : Fin n // x ∉ S} = n - M := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS]
  rw [hbij, Finset.card_univ, Fintype.card_perm, hcard_compl]

private lemma finRotate_pow_zero {l : ℕ} (hl : 0 < l) (m : ℕ) :
    (finRotate l ^ m) ⟨0, hl⟩ = ⟨m % l, Nat.mod_lt m hl⟩ := by
  rcases l with _ | l
  · omega
  · have h := finCycle_eq_finRotate_iterate (n := l + 1) (k := ⟨m % (l + 1), Nat.mod_lt m hl⟩)
    have hstep : ∀ r : ℕ, (hr : r < l + 1) → ((finRotate (l + 1))^[r]) 0 = ⟨r, hr⟩ := by
      intro r hr
      induction r with
      | zero => rfl
      | succ r ih =>
        have hr' : r < l + 1 := by omega
        rw [Function.iterate_succ_apply', ih hr', finRotate_of_lt (by omega)]
    have hlast : ((finRotate (l + 1))^[l]) 0 = Fin.last l :=
      Fin.ext (by simp [hstep l (by omega)])
    have hfix : ((finRotate (l + 1))^[l + 1]) 0 = 0 := by
      rw [Function.iterate_succ_apply', hlast, finRotate_last]
    have hp : IsPeriodicPt (finRotate (l + 1)) (l + 1) (0 : Fin (l + 1)) := hfix
    have hit : ((finRotate (l + 1))^[m % (l + 1)]) 0 = ((finRotate (l + 1))^[m]) 0 :=
      hp.iterate_mod_apply m
    have hzero : (⟨0, hl⟩ : Fin (l + 1)) = 0 := rfl
    rw [hzero, coe_pow, ← hit, ← h]
    ext
    simp

/-- Transporting `finRotate l` along `c : Fin l ↪ Fin n`. -/
private noncomputable def cyclePermOn {n l : ℕ} (c : Fin l ↪ Fin n) :
    Perm {x : Fin n // x ∈ Finset.univ.map c} :=
  Equiv.permCongr
    ((Equiv.ofInjective c c.injective).trans (Equiv.subtypeEquivRight fun x ↦ by simp))
    (finRotate l)

private lemma cyclePermOn_apply {n l : ℕ} (c : Fin l ↪ Fin n) (r : Fin l) :
    cyclePermOn c ⟨c r, Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩ =
      ⟨c (finRotate l r), Finset.mem_map.mpr ⟨finRotate l r, Finset.mem_univ _, rfl⟩⟩ := by
  apply Subtype.ext
  simp only [cyclePermOn, Equiv.permCongr_apply, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.subtypeEquivRight_apply, Equiv.subtypeEquivRight_symm_apply,
    Equiv.ofInjective_symm_apply, Equiv.ofInjective_apply]

private lemma sumElim_injective_of_disjoint {n d₁ d₂ : ℕ} (c₁ : Fin d₁ ↪ Fin n)
    (c₂ : Fin d₂ ↪ Fin n)
    (hdisj : _root_.Disjoint (Finset.univ.map c₁) (Finset.univ.map c₂)) :
    Injective (Sum.elim c₁ c₂) := by
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (c₁.injective hab)
    | inr b =>
      exfalso; rw [Finset.disjoint_left] at hdisj
      exact hdisj (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩)
        (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, hab.symm⟩)
  | inr a =>
    cases b with
    | inl b =>
      exfalso; rw [Finset.disjoint_left] at hdisj
      exact hdisj (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, hab.symm⟩)
        (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩)
    | inr b => exact congrArg Sum.inr (c₂.injective hab)

/-- Transporting `finRotate d₁` and `finRotate d₂` onto disjoint ranges `Finset.univ.map c₁` and
`Finset.univ.map c₂`. -/
private noncomputable def twoCyclesPermOn {n d₁ d₂ : ℕ} (c₁ : Fin d₁ ↪ Fin n) (c₂ : Fin d₂ ↪ Fin n)
    (hdisj : _root_.Disjoint (Finset.univ.map c₁) (Finset.univ.map c₂)) :
    Perm {x : Fin n // x ∈ Finset.univ.map c₁ ∪ Finset.univ.map c₂} :=
  Equiv.permCongr
    ((Equiv.ofInjective (Sum.elim c₁ c₂) (sumElim_injective_of_disjoint c₁ c₂ hdisj)).trans
      (Equiv.subtypeEquivRight fun x ↦ by
        simp only [Set.mem_range, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with ⟨a | b, rfl⟩
          · exact Or.inl ⟨a, rfl⟩
          · exact Or.inr ⟨b, rfl⟩
        · rcases h with ⟨a, rfl⟩ | ⟨b, rfl⟩
          · exact ⟨Sum.inl a, rfl⟩
          · exact ⟨Sum.inr b, rfl⟩))
    ((finRotate d₁).sumCongr (finRotate d₂))

private lemma twoCyclesPermOn_apply_left {n d₁ d₂ : ℕ} (c₁ : Fin d₁ ↪ Fin n) (c₂ : Fin d₂ ↪ Fin n)
    (hdisj : _root_.Disjoint (Finset.univ.map c₁) (Finset.univ.map c₂)) (r : Fin d₁) :
    twoCyclesPermOn c₁ c₂ hdisj
        ⟨c₁ r, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩)⟩ =
      ⟨c₁ (finRotate d₁ r),
        Finset.mem_union_left _ (Finset.mem_map.mpr ⟨finRotate d₁ r, Finset.mem_univ _, rfl⟩)⟩ := by
  apply Subtype.ext
  have hinj := sumElim_injective_of_disjoint c₁ c₂ hdisj
  have h1 : (Equiv.ofInjective (Sum.elim c₁ c₂) hinj).symm
      ⟨c₁ r, Set.mem_range.mpr ⟨Sum.inl r, rfl⟩⟩ = Sum.inl r :=
    (Equiv.ofInjective (Sum.elim c₁ c₂) hinj).symm_apply_apply (Sum.inl r)
  simp only [twoCyclesPermOn, Equiv.permCongr_apply, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.subtypeEquivRight_apply, Equiv.subtypeEquivRight_symm_apply, Equiv.ofInjective_apply]
  rw [h1]
  rfl

private lemma twoCyclesPermOn_apply_right {n d₁ d₂ : ℕ} (c₁ : Fin d₁ ↪ Fin n) (c₂ : Fin d₂ ↪ Fin n)
    (hdisj : _root_.Disjoint (Finset.univ.map c₁) (Finset.univ.map c₂)) (r : Fin d₂) :
    twoCyclesPermOn c₁ c₂ hdisj
        ⟨c₂ r, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩)⟩ =
      ⟨c₂ (finRotate d₂ r), Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨finRotate d₂ r, Finset.mem_univ _, rfl⟩)⟩ := by
  apply Subtype.ext
  have hinj := sumElim_injective_of_disjoint c₁ c₂ hdisj
  have h1 : (Equiv.ofInjective (Sum.elim c₁ c₂) hinj).symm
      ⟨c₂ r, Set.mem_range.mpr ⟨Sum.inr r, rfl⟩⟩ = Sum.inr r :=
    (Equiv.ofInjective (Sum.elim c₁ c₂) hinj).symm_apply_apply (Sum.inr r)
  simp only [twoCyclesPermOn, Equiv.permCongr_apply, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.subtypeEquivRight_apply, Equiv.subtypeEquivRight_symm_apply, Equiv.ofInjective_apply]
  rw [h1]
  rfl

/-- Fiber characterization for a single `l`-cycle `c : Fin l ↪ Fin n`. -/
private lemma restricts_cyclePermOn_iff {n l : ℕ} (hl : 0 < l) (c : Fin l ↪ Fin n)
    (π : Perm (Fin n)) :
    (∀ x (hx : x ∈ Finset.univ.map c), π x = (cyclePermOn c ⟨x, hx⟩).1) ↔
      minimalPeriod π (c ⟨0, hl⟩) = l ∧ ∀ r : Fin l, (π ^ r.1) (c ⟨0, hl⟩) = c r := by
  constructor
  · intro hrest
    have hpow : ∀ m : ℕ, (π ^ m) (c ⟨0, hl⟩) = c ⟨m % l, Nat.mod_lt m hl⟩ := by
      intro m
      induction m with
      | zero => simp [Nat.zero_mod]
      | succ m ih =>
        have hmem : c ⟨m % l, Nat.mod_lt m hl⟩ ∈ Finset.univ.map c :=
          Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
        rw [pow_succ', Perm.mul_apply, ih, hrest _ hmem, cyclePermOn_apply,
          ← finRotate_pow_zero hl m, ← Perm.mul_apply, ← pow_succ', finRotate_pow_zero hl (m + 1)]
    refine ⟨?_, fun r ↦ by rw [hpow r.1]; simp [Nat.mod_eq_of_lt r.2]⟩
    have hper : IsPeriodicPt π l (c ⟨0, hl⟩) := by
      rw [IsPeriodicPt, IsFixedPt, ← coe_pow, hpow l]; simp
    apply le_antisymm (Nat.le_of_dvd hl hper.minimalPeriod_dvd)
    by_contra hlt
    push Not at hlt
    have hm_pos : 0 < minimalPeriod π (c ⟨0, hl⟩) :=
      minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts _)
    have hfix : (π ^ minimalPeriod π (c ⟨0, hl⟩)) (c ⟨0, hl⟩) = c ⟨0, hl⟩ := by
      rw [coe_pow]; exact iterate_minimalPeriod
    rw [hpow] at hfix
    have hidx := congrArg Fin.val (c.injective hfix)
    simp [Nat.mod_eq_of_lt hlt] at hidx
    omega
  · rintro ⟨hper, hpow⟩ x hx
    rcases Finset.mem_map.mp hx with ⟨r, _, rfl⟩
    rw [cyclePermOn_apply, ← hpow r, ← Perm.mul_apply, ← pow_succ']
    by_cases hlast : r.1 + 1 < l
    · have hrot : finRotate l r = ⟨r.1 + 1, hlast⟩ := by
        rcases l with _ | l
        · omega
        · ext; rw [coe_finRotate_of_ne_last]
          intro h; have := congrArg Fin.val h; simp at this; omega
      rw [hrot]
      exact hpow ⟨r.1 + 1, hlast⟩
    · have hrl : r.1 + 1 = l := by omega
      have hrot : finRotate l r = ⟨0, hl⟩ := by
        rcases l with _ | l
        · omega
        · have : r = Fin.last l := Fin.ext (by simp; omega); rw [this, finRotate_last]; rfl
      rw [hrot, hrl]
      calc
        (π ^ l) (c ⟨0, hl⟩) = (π ^ minimalPeriod π (c ⟨0, hl⟩)) (c ⟨0, hl⟩) := by rw [hper]
        _ = c ⟨0, hl⟩ := by rw [coe_pow]; exact iterate_minimalPeriod

/-- Fiber characterization for two disjoint cycles `c₁ : Fin d₁ ↪ Fin n`, `c₂ : Fin d₂ ↪ Fin n`. -/
private lemma restricts_twoCyclesPermOn_iff {n d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (c₁ : Fin d₁ ↪ Fin n) (c₂ : Fin d₂ ↪ Fin n)
    (hdisj : _root_.Disjoint (Finset.univ.map c₁) (Finset.univ.map c₂)) (π : Perm (Fin n)) :
    (∀ x (hx : x ∈ Finset.univ.map c₁ ∪ Finset.univ.map c₂),
        π x = (twoCyclesPermOn c₁ c₂ hdisj ⟨x, hx⟩).1) ↔
      ¬ π.SameCycle (c₁ ⟨0, hd₁⟩) (c₂ ⟨0, hd₂⟩) ∧
        minimalPeriod π (c₁ ⟨0, hd₁⟩) = d₁ ∧ minimalPeriod π (c₂ ⟨0, hd₂⟩) = d₂ ∧
        (∀ r : Fin d₁, (π ^ r.1) (c₁ ⟨0, hd₁⟩) = c₁ r) ∧
        (∀ r : Fin d₂, (π ^ r.1) (c₂ ⟨0, hd₂⟩) = c₂ r) := by
  constructor
  · intro hrest
    have hpow₁ : ∀ m : ℕ, (π ^ m) (c₁ ⟨0, hd₁⟩) = c₁ ⟨m % d₁, Nat.mod_lt m hd₁⟩ := by
      intro m
      induction m with
      | zero => simp [Nat.zero_mod]
      | succ m ih =>
        have hmem : c₁ ⟨m % d₁, Nat.mod_lt m hd₁⟩ ∈ Finset.univ.map c₁ ∪ Finset.univ.map c₂ :=
          Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        rw [pow_succ', Perm.mul_apply, ih, hrest _ hmem, twoCyclesPermOn_apply_left,
          ← finRotate_pow_zero hd₁ m, ← Perm.mul_apply, ← pow_succ', finRotate_pow_zero hd₁ (m + 1)]
    have hpow₂ : ∀ m : ℕ, (π ^ m) (c₂ ⟨0, hd₂⟩) = c₂ ⟨m % d₂, Nat.mod_lt m hd₂⟩ := by
      intro m
      induction m with
      | zero => simp [Nat.zero_mod]
      | succ m ih =>
        have hmem : c₂ ⟨m % d₂, Nat.mod_lt m hd₂⟩ ∈ Finset.univ.map c₁ ∪ Finset.univ.map c₂ :=
          Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        rw [pow_succ', Perm.mul_apply, ih, hrest _ hmem, twoCyclesPermOn_apply_right,
          ← finRotate_pow_zero hd₂ m, ← Perm.mul_apply, ← pow_succ', finRotate_pow_zero hd₂ (m + 1)]
    refine ⟨?_, ?_, ?_, fun r ↦ by rw [hpow₁ r.1]; simp [Nat.mod_eq_of_lt r.2],
      fun r ↦ by rw [hpow₂ r.1]; simp [Nat.mod_eq_of_lt r.2]⟩
    · intro hsc
      rcases hsc.exists_nat_pow_eq with ⟨m, hm⟩
      rw [hpow₁ m] at hm
      rw [Finset.disjoint_left] at hdisj
      exact hdisj (hm ▸ Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    · have hper : IsPeriodicPt π d₁ (c₁ ⟨0, hd₁⟩) := by
        rw [IsPeriodicPt, IsFixedPt, ← coe_pow, hpow₁ d₁]; simp
      apply le_antisymm (Nat.le_of_dvd hd₁ hper.minimalPeriod_dvd)
      by_contra hlt
      push Not at hlt
      have hm_pos : 0 < minimalPeriod π (c₁ ⟨0, hd₁⟩) :=
        minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts _)
      have hfix : (π ^ minimalPeriod π (c₁ ⟨0, hd₁⟩)) (c₁ ⟨0, hd₁⟩) = c₁ ⟨0, hd₁⟩ := by
        rw [coe_pow]; exact iterate_minimalPeriod
      rw [hpow₁] at hfix
      have hidx := congrArg Fin.val (c₁.injective hfix)
      simp [Nat.mod_eq_of_lt hlt] at hidx
      omega
    · have hper : IsPeriodicPt π d₂ (c₂ ⟨0, hd₂⟩) := by
        rw [IsPeriodicPt, IsFixedPt, ← coe_pow, hpow₂ d₂]; simp
      apply le_antisymm (Nat.le_of_dvd hd₂ hper.minimalPeriod_dvd)
      by_contra hlt
      push Not at hlt
      have hm_pos : 0 < minimalPeriod π (c₂ ⟨0, hd₂⟩) :=
        minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts _)
      have hfix : (π ^ minimalPeriod π (c₂ ⟨0, hd₂⟩)) (c₂ ⟨0, hd₂⟩) = c₂ ⟨0, hd₂⟩ := by
        rw [coe_pow]; exact iterate_minimalPeriod
      rw [hpow₂] at hfix
      have hidx := congrArg Fin.val (c₂.injective hfix)
      simp [Nat.mod_eq_of_lt hlt] at hidx
      omega
  · rintro ⟨_, hper₁, hper₂, hpow₁, hpow₂⟩ x hx
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · rcases Finset.mem_map.mp hx₁ with ⟨r, _, rfl⟩
      rw [twoCyclesPermOn_apply_left, ← hpow₁ r, ← Perm.mul_apply, ← pow_succ']
      by_cases hlast : r.1 + 1 < d₁
      · have hrot : finRotate d₁ r = ⟨r.1 + 1, hlast⟩ := by
          rcases d₁ with _ | d₁
          · omega
          · ext; rw [coe_finRotate_of_ne_last]
            intro h; have := congrArg Fin.val h; simp at this; omega
        rw [hrot]
        exact hpow₁ ⟨r.1 + 1, hlast⟩
      · have hrd : r.1 + 1 = d₁ := by omega
        have hrot : finRotate d₁ r = ⟨0, hd₁⟩ := by
          rcases d₁ with _ | d₁
          · omega
          · have : r = Fin.last d₁ := Fin.ext (by simp; omega); rw [this, finRotate_last]; rfl
        rw [hrot, hrd]
        calc
          (π ^ d₁) (c₁ ⟨0, hd₁⟩) = (π ^ minimalPeriod π (c₁ ⟨0, hd₁⟩)) (c₁ ⟨0, hd₁⟩) := by
            rw [hper₁]
          _ = c₁ ⟨0, hd₁⟩ := by rw [coe_pow]; exact iterate_minimalPeriod
    · rcases Finset.mem_map.mp hx₂ with ⟨r, _, rfl⟩
      rw [twoCyclesPermOn_apply_right, ← hpow₂ r, ← Perm.mul_apply, ← pow_succ']
      by_cases hlast : r.1 + 1 < d₂
      · have hrot : finRotate d₂ r = ⟨r.1 + 1, hlast⟩ := by
          rcases d₂ with _ | d₂
          · omega
          · ext; rw [coe_finRotate_of_ne_last]
            intro h; have := congrArg Fin.val h; simp at this; omega
        rw [hrot]
        exact hpow₂ ⟨r.1 + 1, hlast⟩
      · have hrd : r.1 + 1 = d₂ := by omega
        have hrot : finRotate d₂ r = ⟨0, hd₂⟩ := by
          rcases d₂ with _ | d₂
          · omega
          · have : r = Fin.last d₂ := Fin.ext (by simp; omega); rw [this, finRotate_last]; rfl
        rw [hrot, hrd]
        calc
          (π ^ d₂) (c₂ ⟨0, hd₂⟩) = (π ^ minimalPeriod π (c₂ ⟨0, hd₂⟩)) (c₂ ⟨0, hd₂⟩) := by
            rw [hper₂]
          _ = c₂ ⟨0, hd₂⟩ := by rw [coe_pow]; exact iterate_minimalPeriod

end CycleGluing

/-! ### Cycle-embedding builders and the four orbit-counting kernels -/

section OrbitKernels

private lemma descFactorial_mul_factorial_eq {a b : ℕ} (hab : b ≤ a) :
    a.descFactorial b * (a - b).factorial = a.factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : a - b = (a - (b + 1)) + 1 := by omega
    rw [Nat.descFactorial_succ]
    calc
      (a - b) * a.descFactorial b * (a - (b + 1)).factorial =
          a.descFactorial b * (((a - (b + 1)) + 1) * (a - (b + 1)).factorial) := by
        rw [← h1]; ring
      _ = a.descFactorial b * (a - b).factorial := by rw [← Nat.factorial_succ, ← h1]
      _ = a.factorial := ih (by omega)

private def embedOnePoint {n d : ℕ} (i : Fin n) (hd : 1 ≤ d)
    (v : Fin (d - 1) ↪ {x : Fin n // x ≠ i}) : Fin d ↪ Fin n where
  toFun r := if h0 : r.1 = 0 then i else (v ⟨r.1 - 1, by omega⟩).1
  inj' := by
    intro r₁ r₂ h; dsimp only at h; split_ifs at h
    · ext; omega
    · exfalso; exact (v _).2 h.symm
    · exfalso; exact (v _).2 h
    · have hv := congrArg Fin.val (v.injective (Subtype.ext h)); dsimp only at hv; ext; omega

private lemma embedOnePoint_succ {n d : ℕ} (i : Fin n) (hd : 1 ≤ d)
    (v : Fin (d - 1) ↪ {x : Fin n // x ≠ i}) (k : ℕ) (hk : k + 1 < d) :
    embedOnePoint i hd v ⟨k + 1, hk⟩ = (v ⟨k, by omega⟩).1 := by
  simp [embedOnePoint]

private def idxTwo {l : ℕ} (t : ℕ) (ht : 1 ≤ t) (htl : t < l) (r : Fin l) :
    Fin 2 ⊕ Fin (l - 2) :=
  if h0 : r.1 = 0 then Sum.inl 0
  else if ht_eq : r.1 = t then Sum.inl 1
  else if hlt : r.1 < t then Sum.inr ⟨r.1 - 1, have := r.2; by omega⟩
  else Sum.inr ⟨r.1 - 2, have := r.2; by omega⟩

private lemma idxTwo_injective {l : ℕ} (t : ℕ) (ht : 1 ≤ t) (htl : t < l) :
    Injective (idxTwo t ht htl) := by
  intro r₁ r₂ h
  unfold idxTwo at h
  split_ifs at h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at h <;> ext <;> omega

private def unfillTwo {l : ℕ} (t : ℕ) (ht : 1 ≤ t) (htl : t < l) (s : Fin (l - 2)) : Fin l :=
  if s.1 < t - 1 then ⟨s.1 + 1, by omega⟩ else ⟨s.1 + 2, by omega⟩

private lemma unfillTwo_val_of_lt {l t : ℕ} (ht : 1 ≤ t) (htl : t < l) (s : Fin (l - 2))
    (hs : s.1 < t - 1) : (unfillTwo t ht htl s).1 = s.1 + 1 := by
  simp [unfillTwo, hs]

private lemma unfillTwo_val_of_ge {l t : ℕ} (ht : 1 ≤ t) (htl : t < l) (s : Fin (l - 2))
    (hs : ¬ s.1 < t - 1) : (unfillTwo t ht htl s).1 = s.1 + 2 := by
  simp [unfillTwo, hs]

private lemma idxTwo_unfillTwo {l : ℕ} (t : ℕ) (ht : 1 ≤ t) (htl : t < l) (s : Fin (l - 2)) :
    idxTwo t ht htl (unfillTwo t ht htl s) = Sum.inr s := by
  have hs := s.2
  unfold idxTwo unfillTwo
  split_ifs <;> first
    | (exfalso; simp only at *; omega)
    | congr 1

private def embedTwoPoints {n l : ℕ} (i j : Fin n) (hij : i ≠ j)
    (t : ℕ) (ht : 1 ≤ t) (htl : t < l)
    (v : Fin (l - 2) ↪ {x : Fin n // x ≠ i ∧ x ≠ j}) : Fin l ↪ Fin n where
  toFun r := match idxTwo t ht htl r with
    | Sum.inl 0 => i
    | Sum.inl 1 => j
    | Sum.inr s => (v s).1
  inj' := by
    intro r₁ r₂ h
    dsimp only at h
    apply idxTwo_injective t ht htl
    rcases h1 : idxTwo t ht htl r₁ with a₁ | s₁ <;> rcases h2 : idxTwo t ht htl r₂ with a₂ | s₂
    · fin_cases a₁ <;> fin_cases a₂ <;> simp_all
    · fin_cases a₁ <;> simp_all only [ne_eq]
      · exact False.elim ((v s₂).2.1 h.symm)
      · exact False.elim ((v s₂).2.2 h.symm)
    · fin_cases a₂ <;> simp_all only [ne_eq]
      · exact False.elim ((v s₁).2.1 h)
      · exact False.elim ((v s₁).2.2 h)
    · simp only [h1, h2] at h
      exact congrArg Sum.inr (v.injective (Subtype.ext h))

private lemma embedTwoPoints_zero {n l : ℕ} (i j : Fin n) (hij : i ≠ j)
    (t : ℕ) (ht : 1 ≤ t) (htl : t < l)
    (v : Fin (l - 2) ↪ {x : Fin n // x ≠ i ∧ x ≠ j}) :
    embedTwoPoints i j hij t ht htl v ⟨0, by omega⟩ = i := by
  simp [embedTwoPoints, idxTwo]

private lemma embedTwoPoints_t {n l : ℕ} (i j : Fin n) (hij : i ≠ j)
    (t : ℕ) (ht : 1 ≤ t) (htl : t < l)
    (v : Fin (l - 2) ↪ {x : Fin n // x ≠ i ∧ x ≠ j}) :
    embedTwoPoints i j hij t ht htl v ⟨t, htl⟩ = j := by
  simp [embedTwoPoints, idxTwo, show t ≠ 0 by omega]

private lemma embedTwoPoints_unfillTwo {n l : ℕ} (i j : Fin n) (hij : i ≠ j)
    (t : ℕ) (ht : 1 ≤ t) (htl : t < l)
    (v : Fin (l - 2) ↪ {x : Fin n // x ≠ i ∧ x ≠ j}) (s : Fin (l - 2)) :
    embedTwoPoints i j hij t ht htl v (unfillTwo t ht htl s) = (v s).1 := by
  change (match idxTwo t ht htl (unfillTwo t ht htl s) with
    | Sum.inl 0 => i
    | Sum.inl 1 => j
    | Sum.inr s => (v s).1) = (v s).1
  rw [idxTwo_unfillTwo]

private lemma two_mul_mod_ne {l t : ℕ} (ht : 1 ≤ t) (htl : t < l) (hl2t : l ≠ 2 * t) :
    (2 * t) % l ≠ 0 ∧ (2 * t) % l ≠ t := by
  refine ⟨?_, ?_⟩
  · intro h
    rcases Nat.dvd_of_mod_eq_zero h with ⟨q, hq⟩
    rcases q with _ | _ | _ | q
    · omega
    · omega
    · omega
    · have h3 : 3 * l ≤ l * (q + 3) := by
        calc 3 * l = l * 3 := mul_comm 3 l
          _ ≤ l * (q + 3) := Nat.mul_le_mul_left l (by omega)
      have hle : 3 * l ≤ 2 * t := hq ▸ h3
      omega
  · intro h
    have hmod : 2 * t ≡ t [MOD l] := by rw [Nat.ModEq, h, Nat.mod_eq_of_lt htl]
    have hdvd : l ∣ t := by
      have hsub : 2 * t - t = t := by omega
      rw [← hsub]; exact (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
    exact Nat.not_dvd_of_pos_of_lt (by omega) htl hdvd

private def idxThree {l : ℕ} (t u : ℕ) (ht : 1 ≤ t) (htl : t < l) (hu0 : u ≠ 0) (hut : u ≠ t)
    (hul : u < l) (r : Fin l) : Fin 3 ⊕ Fin (l - 3) :=
  have hr : r.1 < l := r.2
  if h0 : r.1 = 0 then Sum.inl 0
  else if ht_eq : r.1 = t then Sum.inl 1
  else if hu_eq : r.1 = u then Sum.inl 2
  else if hle : t ≤ u then
    if hlt1 : r.1 < t then Sum.inr ⟨r.1 - 1, by omega⟩
    else if hlt2 : r.1 < u then Sum.inr ⟨r.1 - 2, by omega⟩
    else Sum.inr ⟨r.1 - 3, by omega⟩
  else
    if hlt1 : r.1 < u then Sum.inr ⟨r.1 - 1, by omega⟩
    else if hlt2 : r.1 < t then Sum.inr ⟨r.1 - 2, by omega⟩
    else Sum.inr ⟨r.1 - 3, by omega⟩

private lemma idxThree_injective {l : ℕ} (t u : ℕ) (ht : 1 ≤ t) (htl : t < l) (hu0 : u ≠ 0)
    (hut : u ≠ t) (hul : u < l) :
    Injective (idxThree t u ht htl hu0 hut hul) := by
  intro r₁ r₂ h
  unfold idxThree at h
  split_ifs at h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at h <;> ext <;> omega

private def unfillThreeAux {l : ℕ} (t u : ℕ) (ht : 1 ≤ t) (htl : t < l)
    (s : Fin (l - 3)) : Fin l :=
  if t ≤ u then
    if s.1 < t - 1 then ⟨s.1 + 1, by omega⟩
    else if s.1 < u - 2 then ⟨s.1 + 2, by omega⟩
    else ⟨s.1 + 3, by omega⟩
  else
    if s.1 < u - 1 then ⟨s.1 + 1, by omega⟩
    else if s.1 < t - 2 then ⟨s.1 + 2, by omega⟩
    else ⟨s.1 + 3, by omega⟩

private def unfillThree {l : ℕ} (t : ℕ) (ht : 1 ≤ t) (htl : t < l)
    (s : Fin (l - 3)) : Fin l :=
  unfillThreeAux t ((2 * t) % l) ht htl s

private lemma idxThree_unfillThreeAux {l : ℕ} (t u : ℕ) (ht : 1 ≤ t) (htl : t < l) (hu0 : u ≠ 0)
    (hut : u ≠ t) (hul : u < l) (s : Fin (l - 3)) :
    idxThree t u ht htl hu0 hut hul (unfillThreeAux t u ht htl s) = Sum.inr s := by
  have hs := s.2
  unfold idxThree unfillThreeAux
  dsimp only
  split_ifs <;> first
    | (exfalso; dsimp only at *; omega)
    | congr 1

private lemma idxThree_unfillThree {l : ℕ} (t : ℕ) (ht : 1 ≤ t) (htl : t < l) (hl2t : l ≠ 2 * t)
    (s : Fin (l - 3)) :
    idxThree t ((2 * t) % l) ht htl (two_mul_mod_ne ht htl hl2t).1
      (two_mul_mod_ne ht htl hl2t).2 (Nat.mod_lt _ (by omega))
      (unfillThree t ht htl s) = Sum.inr s :=
  idxThree_unfillThreeAux t ((2 * t) % l) ht htl (two_mul_mod_ne ht htl hl2t).1
    (two_mul_mod_ne ht htl hl2t).2 (Nat.mod_lt _ (by omega)) s

private lemma unfillThreeAux_inv {l : ℕ} (t u : ℕ) (ht : 1 ≤ t) (htl : t < l) (hu0 : u ≠ 0)
    (hut : u ≠ t) (hul : u < l) (r : Fin l) (hr0 : r.1 ≠ 0) (hrt : r.1 ≠ t) (hru : r.1 ≠ u) :
    ∃ s : Fin (l - 3), unfillThreeAux t u ht htl s = r := by
  have hr_lt := r.2
  rcases le_total t u with hle | hle
  · by_cases hr1 : r.1 < t
    · refine ⟨⟨r.1 - 1, by omega⟩, ?_⟩
      ext; unfold unfillThreeAux
      split_ifs <;> first | (exfalso; simp only at *; omega) | (simp only; omega)
    · by_cases hr2 : r.1 < u
      · refine ⟨⟨r.1 - 2, by omega⟩, ?_⟩
        ext; unfold unfillThreeAux
        split_ifs <;> first | (exfalso; simp only at *; omega) | (simp only; omega)
      · refine ⟨⟨r.1 - 3, by omega⟩, ?_⟩
        ext; unfold unfillThreeAux
        split_ifs <;> first | (exfalso; simp only at *; omega) | (simp only; omega)
  · by_cases hr1 : r.1 < u
    · refine ⟨⟨r.1 - 1, by omega⟩, ?_⟩
      ext; unfold unfillThreeAux
      split_ifs <;> first | (exfalso; simp only at *; omega) | (simp only; omega)
    · by_cases hr2 : r.1 < t
      · refine ⟨⟨r.1 - 2, by omega⟩, ?_⟩
        ext; unfold unfillThreeAux
        split_ifs <;> first | (exfalso; simp only at *; omega) | (simp only; omega)
      · refine ⟨⟨r.1 - 3, by omega⟩, ?_⟩
        ext; unfold unfillThreeAux
        split_ifs <;> first | (exfalso; simp only at *; omega) | (simp only; omega)

private def embedThreePoints {n l : ℕ} (i j y : Fin n) (hij : i ≠ j) (hiy : i ≠ y) (hjy : j ≠ y)
    (t : ℕ) (ht : 1 ≤ t) (htl : t < l) (hl2t : l ≠ 2 * t)
    (v : Fin (l - 3) ↪ {x : Fin n // x ≠ i ∧ x ≠ j ∧ x ≠ y}) : Fin l ↪ Fin n where
  toFun r :=
    match idxThree t ((2 * t) % l) ht htl (two_mul_mod_ne ht htl hl2t).1
      (two_mul_mod_ne ht htl hl2t).2 (Nat.mod_lt _ (by omega)) r with
    | Sum.inl 0 => i
    | Sum.inl 1 => j
    | Sum.inl 2 => y
    | Sum.inr s => (v s).1
  inj' := by
    intro r₁ r₂ h
    dsimp only at h
    apply idxThree_injective t ((2 * t) % l) ht htl (two_mul_mod_ne ht htl hl2t).1
      (two_mul_mod_ne ht htl hl2t).2 (Nat.mod_lt _ (by omega))
    rcases h1 : idxThree t ((2 * t) % l) ht htl (two_mul_mod_ne ht htl hl2t).1
      (two_mul_mod_ne ht htl hl2t).2 (Nat.mod_lt _ (by omega)) r₁ with a₁ | s₁ <;>
    rcases h2 : idxThree t ((2 * t) % l) ht htl (two_mul_mod_ne ht htl hl2t).1
      (two_mul_mod_ne ht htl hl2t).2 (Nat.mod_lt _ (by omega)) r₂ with a₂ | s₂
    · fin_cases a₁ <;> fin_cases a₂ <;> simp_all
    · fin_cases a₁ <;> simp_all only [ne_eq]
      · exact False.elim ((v s₂).2.1 h.symm)
      · exact False.elim ((v s₂).2.2.1 h.symm)
      · exact False.elim ((v s₂).2.2.2 h.symm)
    · fin_cases a₂ <;> simp_all only [ne_eq]
      · exact False.elim ((v s₁).2.1 h)
      · exact False.elim ((v s₁).2.2.1 h)
      · exact False.elim ((v s₁).2.2.2 h)
    · simp only [h1, h2] at h
      exact congrArg Sum.inr (v.injective (Subtype.ext h))

private lemma unfillThreeAux_ne {l : ℕ} (t u : ℕ) (ht : 1 ≤ t) (htl : t < l) (_hu0 : u ≠ 0)
    (_hut : u ≠ t) (_hul : u < l) (s : Fin (l - 3)) :
    (unfillThreeAux t u ht htl s).1 ≠ 0 ∧
      (unfillThreeAux t u ht htl s).1 ≠ t ∧
      (unfillThreeAux t u ht htl s).1 ≠ u := by
  have hs := s.2
  unfold unfillThreeAux; split_ifs <;> simp only <;> refine ⟨by omega, by omega, by omega⟩

private lemma unfillThree_ne {l t : ℕ} (ht : 1 ≤ t) (htl : t < l) (hl2t : l ≠ 2 * t)
    (s : Fin (l - 3)) :
    (unfillThree t ht htl s).1 ≠ 0 ∧ (unfillThree t ht htl s).1 ≠ t ∧
      (unfillThree t ht htl s).1 ≠ (2 * t) % l :=
  unfillThreeAux_ne t ((2 * t) % l) ht htl (two_mul_mod_ne ht htl hl2t).1
    (two_mul_mod_ne ht htl hl2t).2 (Nat.mod_lt _ (by omega)) s

private lemma unfillThreeAux_injective {l : ℕ} (t u : ℕ) (ht : 1 ≤ t) (htl : t < l) :
    Injective (unfillThreeAux t u ht htl) := by
  intro s₁ s₂ h
  have hs₁ := s₁.2
  have hs₂ := s₂.2
  have hval := congrArg Fin.val h
  unfold unfillThreeAux at hval
  split_ifs at hval <;> simp only at hval <;> ext <;> omega

private lemma unfillThree_injective {l t : ℕ} (ht : 1 ≤ t) (htl : t < l) :
    Injective (unfillThree t ht htl) :=
  unfillThreeAux_injective t ((2 * t) % l) ht htl

private lemma embedThreePoints_unfillThree {n l : ℕ} (i j y : Fin n)
    (hij : i ≠ j) (hiy : i ≠ y) (hjy : j ≠ y)
    (t : ℕ) (ht : 1 ≤ t) (htl : t < l) (hl2t : l ≠ 2 * t)
    (v : Fin (l - 3) ↪ {x : Fin n // x ≠ i ∧ x ≠ j ∧ x ≠ y}) (s : Fin (l - 3)) :
    embedThreePoints i j y hij hiy hjy t ht htl hl2t v (unfillThree t ht htl s) = (v s).1 := by
  change (match idxThree t ((2 * t) % l) ht htl (two_mul_mod_ne ht htl hl2t).1
      (two_mul_mod_ne ht htl hl2t).2 (Nat.mod_lt _ (by omega))
      (unfillThree t ht htl s) with
    | Sum.inl 0 => i
    | Sum.inl 1 => j
    | Sum.inl 2 => y
    | Sum.inr s => (v s).1) = (v s).1
  rw [idxThree_unfillThree t ht htl hl2t]

private lemma card_subtype_ne_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Fintype.card {x : Fin n // x ≠ i ∧ x ≠ j} = n - 2 := by
  have hsub : (Finset.univ.filter fun x : Fin n ↦ x ≠ i ∧ x ≠ j) =
      (Finset.univ.erase i).erase j := by ext x; simp [and_comm]
  rw [Fintype.card_subtype, hsub,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  omega

private lemma card_subtype_ne_three {n : ℕ} {i j y : Fin n} (hij : i ≠ j) (hiy : i ≠ y)
    (hjy : j ≠ y) :
    Fintype.card {x : Fin n // x ≠ i ∧ x ≠ j ∧ x ≠ y} = n - 3 := by
  have hsub : (Finset.univ.filter fun x : Fin n ↦ x ≠ i ∧ x ≠ j ∧ x ≠ y) =
      ((Finset.univ.erase i).erase j).erase y := by ext x; simp; tauto
  rw [Fintype.card_subtype, hsub,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr
      ⟨hjy.symm, Finset.mem_erase.mpr ⟨hiy.symm, Finset.mem_univ y⟩⟩),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  omega

private lemma disjoint_restrictionFiber {n : ℕ} {Emb : Type*} (S : Emb → Finset (Fin n))
    (f : ∀ v, S v → Fin n) {v₁ v₂ : Emb} (hne : v₁ ≠ v₂)
    (hinj : ∀ π : Perm (Fin n),
      (∀ x (hx : x ∈ S v₁), π x = f v₁ ⟨x, hx⟩) →
      (∀ x (hx : x ∈ S v₂), π x = f v₂ ⟨x, hx⟩) → v₁ = v₂) :
    _root_.Disjoint
      (Finset.univ.filter fun π : Perm (Fin n) ↦ ∀ x (hx : x ∈ S v₁), π x = f v₁ ⟨x, hx⟩)
      (Finset.univ.filter fun π : Perm (Fin n) ↦ ∀ x (hx : x ∈ S v₂), π x = f v₂ ⟨x, hx⟩) := by
  rw [Finset.disjoint_left]; intro π h1 h2
  rw [Finset.mem_filter] at h1 h2
  exact hne (hinj π h1.2 h2.2)

/-- **Kernel 1**: Number of `π : Perm (Fin n)` with `minimalPeriod π i = l` and `(π ^ t) i = j`
equals `(n - 2)!` whenever `i ≠ j` and `1 ≤ t < l ≤ n`. -/
theorem card_perm_minimalPeriod_and_pow_eq {n l t : ℕ} {i j : Fin n}
    (hij : i ≠ j) (ht : 1 ≤ t) (htl : t < l) (hln : l ≤ n) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦ minimalPeriod π i = l ∧ (π ^ t) i = j).card =
      (n - 2).factorial := by
  classical
  let Emb := Fin (l - 2) ↪ {x : Fin n // x ≠ i ∧ x ≠ j}
  let fiber : Emb → Finset (Perm (Fin n)) := fun v ↦
    Finset.univ.filter fun π : Perm (Fin n) ↦
      ∀ x (hx : x ∈ Finset.univ.map (embedTwoPoints i j hij t ht htl v)),
        π x = (cyclePermOn (embedTwoPoints i j hij t ht htl v) ⟨x, hx⟩).1
  have hdisj : ∀ v₁ ∈ (Finset.univ : Finset Emb), ∀ v₂ ∈ (Finset.univ : Finset Emb),
      v₁ ≠ v₂ → _root_.Disjoint (fiber v₁) (fiber v₂) := fun _ _ _ _ hne ↦
    disjoint_restrictionFiber
      (fun v : Emb ↦ Finset.univ.map (embedTwoPoints i j hij t ht htl v))
      (fun v x ↦ (cyclePermOn (embedTwoPoints i j hij t ht htl v) x).1)
      hne fun π h1 h2 ↦ by
      have hp1 := (restricts_cyclePermOn_iff (by omega) _ π).mp h1
      have hp2 := (restricts_cyclePermOn_iff (by omega) _ π).mp h2
      refine Embedding.ext fun s ↦ Subtype.ext ?_
      have hs1 := hp1.2 (unfillTwo t ht htl s)
      have hs2 := hp2.2 (unfillTwo t ht htl s)
      rw [embedTwoPoints_zero, embedTwoPoints_unfillTwo] at hs1
      rw [embedTwoPoints_zero, embedTwoPoints_unfillTwo] at hs2
      exact hs1.symm.trans hs2
  have hunion : (Finset.univ : Finset Emb).biUnion fiber =
      Finset.univ.filter fun π : Perm (Fin n) ↦ minimalPeriod π i = l ∧ (π ^ t) i = j := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
    constructor
    · rintro ⟨v, hv⟩
      have hp := (restricts_cyclePermOn_iff (by omega) _ π).mp hv
      rw [embedTwoPoints_zero] at hp
      exact ⟨hp.1, by simpa [embedTwoPoints_t] using hp.2 ⟨t, htl⟩⟩
    · rintro ⟨hper, hpow_t⟩
      have hinj_iter : Set.InjOn (fun m ↦ (π ^ m) i) (Finset.range l) := by
        intro a ha b hb hab
        rw [Finset.coe_range, Set.mem_Iio] at ha hb; rw [← hper] at ha hb
        dsimp only at hab; rw [coe_pow, coe_pow] at hab
        exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp hab
      let v : Emb :=
        ⟨fun s ↦ ⟨(π ^ (unfillTwo t ht htl s).1) i, by
          have hu_lt := (unfillTwo t ht htl s).2
          have hu0 : (unfillTwo t ht htl s).1 ≠ 0 := by
            unfold unfillTwo; split_ifs <;> dsimp only [] <;> omega
          have hut : (unfillTwo t ht htl s).1 ≠ t := by
            unfold unfillTwo; split_ifs <;> dsimp only [] <;> omega
          refine ⟨fun hi ↦ hu0 (hinj_iter (Finset.mem_coe.mpr (Finset.mem_range.mpr hu_lt))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hi),
            fun hj ↦ hut (hinj_iter (Finset.mem_coe.mpr (Finset.mem_range.mpr hu_lt))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr htl)) (hj.trans hpow_t.symm))⟩⟩,
          fun s₁ s₂ h ↦ by
            have hval := congrArg Subtype.val h; dsimp only [] at hval
            have hu_eq := hinj_iter
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (unfillTwo t ht htl s₁).2))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (unfillTwo t ht htl s₂).2)) hval
            unfold unfillTwo at hu_eq
            split_ifs at hu_eq <;> dsimp only [] at hu_eq <;> exact Fin.ext (by omega)⟩
      have hv_apply : ∀ s : Fin (l - 2), (v s).1 = (π ^ (unfillTwo t ht htl s).1) i :=
        fun _ ↦ rfl
      refine ⟨v, (restricts_cyclePermOn_iff (by omega) _ π).mpr ⟨?_, fun r ↦ ?_⟩⟩
      · rwa [embedTwoPoints_zero]
      · rw [embedTwoPoints_zero]; have hr_lt := r.2
        simp only [embedTwoPoints, idxTwo, Embedding.coeFn_mk]
        split_ifs with hr0 hrt hrlt
        · simp [hr0]
        · rw [hrt, hpow_t]
        · dsimp only []; rw [hv_apply]; congr 1
          rw [unfillTwo_val_of_lt ht htl _ (by change r.1 - 1 < t - 1; omega)]
          congr 1; change r.1 = (r.1 - 1) + 1; omega
        · dsimp only []; rw [hv_apply]; congr 1
          rw [unfillTwo_val_of_ge ht htl _ (by change ¬ (r.1 - 2 < t - 1); omega)]
          congr 1; change r.1 = (r.1 - 2) + 2; omega
  rw [← hunion, Finset.card_biUnion hdisj]
  have hfib_card : ∀ v : Emb, (fiber v).card = (n - l).factorial := fun v ↦
    card_perm_restrict_eq (Finset.univ.map (embedTwoPoints i j hij t ht htl v)) (by simp) _
  dsimp only [Emb]
  simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
    card_subtype_ne_two hij, Fintype.card_fin, smul_eq_mul]
  have hsub : (n - 2) - (l - 2) = n - l := by omega
  have hfact := descFactorial_mul_factorial_eq (show l - 2 ≤ n - 2 by omega)
  rwa [hsub] at hfact

/-- **Kernel 2**: Number of `π : Perm (Fin n)` with `¬ π.SameCycle i j`, `minimalPeriod π i = d₁`,
and `minimalPeriod π j = d₂` equals `(n - 2)!` whenever `i ≠ j`, `1 ≤ d₁`, `1 ≤ d₂`, and
`d₁ + d₂ ≤ n`. -/
theorem card_perm_not_sameCycle_minimalPeriod {n d₁ d₂ : ℕ} {i j : Fin n}
    (hij : i ≠ j) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hsum : d₁ + d₂ ≤ n) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦
      ¬ π.SameCycle i j ∧ minimalPeriod π i = d₁ ∧ minimalPeriod π j = d₂).card =
      (n - 2).factorial := by
  classical
  let Emb := Fin ((d₁ - 1) + (d₂ - 1)) ↪ {x : Fin n // x ≠ i ∧ x ≠ j}
  let v₁Of : Emb → Fin (d₁ - 1) ↪ {x : Fin n // x ≠ i} := fun v ↦
    ⟨fun s ↦ ⟨(v ⟨s.1, by omega⟩).1, (v ⟨s.1, by omega⟩).2.1⟩, fun s₁ s₂ h ↦ by
      have hv := congrArg Subtype.val h; dsimp only [] at hv
      have := congrArg Fin.val (v.injective (Subtype.ext hv)); dsimp only [] at this; ext; omega⟩
  let v₂Of : Emb → Fin (d₂ - 1) ↪ {x : Fin n // x ≠ j} := fun v ↦
    ⟨fun s ↦ ⟨(v ⟨(d₁ - 1) + s.1, by omega⟩).1, (v ⟨(d₁ - 1) + s.1, by omega⟩).2.2⟩,
      fun s₁ s₂ h ↦ by
        have hv := congrArg Subtype.val h; dsimp only [] at hv
        have := congrArg Fin.val (v.injective (Subtype.ext hv)); dsimp only [] at this; ext; omega⟩
  have hv₁_val : ∀ (v : Emb) (s : Fin (d₁ - 1)), (v₁Of v s).1 = (v ⟨s.1, by omega⟩).1 :=
    fun _ _ ↦ rfl
  have hv₂_val : ∀ (v : Emb) (s : Fin (d₂ - 1)),
      (v₂Of v s).1 = (v ⟨(d₁ - 1) + s.1, by omega⟩).1 := fun _ _ ↦ rfl
  have hdisj_c : ∀ v : Emb, _root_.Disjoint (Finset.univ.map (embedOnePoint i hd₁ (v₁Of v)))
      (Finset.univ.map (embedOnePoint j hd₂ (v₂Of v))) := by
    intro v; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨r₂, _, h12⟩
    simp only [embedOnePoint, v₁Of, v₂Of, Embedding.coeFn_mk] at h12
    split_ifs at h12
    · exact hij h12.symm
    · exact (v _).2.2 h12.symm
    · exact (v _).2.1 h12
    · have := congrArg Fin.val (v.injective (Subtype.ext h12)); dsimp only [] at this; omega
  let fiber : Emb → Finset (Perm (Fin n)) := fun v ↦
    Finset.univ.filter fun π : Perm (Fin n) ↦
      ∀ x (hx : x ∈ Finset.univ.map (embedOnePoint i hd₁ (v₁Of v)) ∪
          Finset.univ.map (embedOnePoint j hd₂ (v₂Of v))),
        π x = (twoCyclesPermOn (embedOnePoint i hd₁ (v₁Of v)) (embedOnePoint j hd₂ (v₂Of v))
          (hdisj_c v) ⟨x, hx⟩).1
  have hdisj : ∀ v₁ ∈ (Finset.univ : Finset Emb), ∀ v₂ ∈ (Finset.univ : Finset Emb),
      v₁ ≠ v₂ → _root_.Disjoint (fiber v₁) (fiber v₂) := fun v₁ _ v₂ _ hne ↦
    disjoint_restrictionFiber
      (fun v : Emb ↦ Finset.univ.map (embedOnePoint i hd₁ (v₁Of v)) ∪
        Finset.univ.map (embedOnePoint j hd₂ (v₂Of v)))
      (fun v x ↦ (twoCyclesPermOn (embedOnePoint i hd₁ (v₁Of v))
        (embedOnePoint j hd₂ (v₂Of v)) (hdisj_c v) x).1)
      hne fun π h1 h2 ↦ by
      have hp1 := (restricts_twoCyclesPermOn_iff (by omega) (by omega) _ _ (hdisj_c v₁) π).mp h1
      have hp2 := (restricts_twoCyclesPermOn_iff (by omega) (by omega) _ _ (hdisj_c v₂) π).mp h2
      have h0₁ : embedOnePoint i hd₁ (v₁Of v₁) ⟨0, by omega⟩ = i := by simp [embedOnePoint]
      have h0₂ : embedOnePoint i hd₁ (v₁Of v₂) ⟨0, by omega⟩ = i := by simp [embedOnePoint]
      have hj₁ : embedOnePoint j hd₂ (v₂Of v₁) ⟨0, by omega⟩ = j := by simp [embedOnePoint]
      have hj₂ : embedOnePoint j hd₂ (v₂Of v₂) ⟨0, by omega⟩ = j := by simp [embedOnePoint]
      refine Embedding.ext fun s ↦ Subtype.ext ?_
      by_cases hs1 : s.1 < d₁ - 1
      · have ha := hp1.2.2.2.1 ⟨s.1 + 1, by omega⟩
        have hb := hp2.2.2.2.1 ⟨s.1 + 1, by omega⟩
        rw [h0₁, embedOnePoint_succ] at ha; rw [h0₂, embedOnePoint_succ] at hb
        exact ha.symm.trans hb
      · have ha := hp1.2.2.2.2 ⟨s.1 - (d₁ - 1) + 1, by omega⟩
        have hb := hp2.2.2.2.2 ⟨s.1 - (d₁ - 1) + 1, by omega⟩
        rw [hj₁, embedOnePoint_succ] at ha; rw [hj₂, embedOnePoint_succ] at hb
        rw [hv₂_val] at ha hb
        have hidx : (⟨(d₁ - 1) + (s.1 - (d₁ - 1)), by omega⟩ : Fin ((d₁ - 1) + (d₂ - 1))) = s := by
          ext; change (d₁ - 1) + (s.1 - (d₁ - 1)) = s.1; omega
        rw [hidx] at ha hb
        exact ha.symm.trans hb
  have hunion : (Finset.univ : Finset Emb).biUnion fiber =
      Finset.univ.filter fun π : Perm (Fin n) ↦
        ¬ π.SameCycle i j ∧ minimalPeriod π i = d₁ ∧ minimalPeriod π j = d₂ := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
    constructor
    · rintro ⟨v, hv⟩
      have hp := (restricts_twoCyclesPermOn_iff (by omega) (by omega) _ _ (hdisj_c v) π).mp hv
      have h0₁ : embedOnePoint i hd₁ (v₁Of v) ⟨0, by omega⟩ = i := by simp [embedOnePoint]
      have h0₂ : embedOnePoint j hd₂ (v₂Of v) ⟨0, by omega⟩ = j := by simp [embedOnePoint]
      rw [h0₁, h0₂] at hp
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    · rintro ⟨hnsc, hper₁, hper₂⟩
      have hinj₁ : Set.InjOn (fun m ↦ (π ^ m) i) (Finset.range d₁) := by
        intro a ha b hb hab
        rw [Finset.coe_range, Set.mem_Iio] at ha hb; rw [← hper₁] at ha hb
        dsimp only [] at hab; rw [coe_pow, coe_pow] at hab
        exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp hab
      have hinj₂ : Set.InjOn (fun m ↦ (π ^ m) j) (Finset.range d₂) := by
        intro a ha b hb hab
        rw [Finset.coe_range, Set.mem_Iio] at ha hb; rw [← hper₂] at ha hb
        dsimp only [] at hab; rw [coe_pow, coe_pow] at hab
        exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp hab
      let v : Emb :=
        ⟨fun s ↦
          if hs1 : s.1 < d₁ - 1 then
            ⟨(π ^ (s.1 + 1)) i, ⟨fun hi ↦ by
                have := hinj₁
                  (Finset.mem_coe.mpr (Finset.mem_range.mpr (show s.1 + 1 < d₁ by omega)))
                  (Finset.mem_coe.mpr (Finset.mem_range.mpr (show 0 < d₁ by omega))) hi; omega,
              fun hj ↦ hnsc ⟨((s.1 + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact hj⟩⟩⟩
          else
            ⟨(π ^ (s.1 - (d₁ - 1) + 1)) j, ⟨fun hi ↦
                hnsc (SameCycle.trans ⟨-((s.1 - (d₁ - 1) + 1 : ℕ) : ℤ), by
                  rw [zpow_neg, zpow_natCast, ← hi]
                  exact Equiv.symm_apply_apply (π ^ (s.1 - (d₁ - 1) + 1)) j⟩ SameCycle.rfl),
              fun hj ↦ by
                have := hinj₂
                  (Finset.mem_coe.mpr
                    (Finset.mem_range.mpr (show s.1 - (d₁ - 1) + 1 < d₂ by omega)))
                  (Finset.mem_coe.mpr (Finset.mem_range.mpr (show 0 < d₂ by omega))) hj; omega⟩⟩,
          fun s₁ s₂ h ↦ by
            have hval := congrArg Subtype.val h
            dsimp only [] at hval
            split_ifs at hval with h1 h2 h2'
            · have := hinj₁
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (show s₁.1 + 1 < d₁ by omega)))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (show s₂.1 + 1 < d₁ by omega))) hval
              ext; omega
            · exfalso; refine hnsc ⟨-((s₂.1 - (d₁ - 1) + 1 : ℕ) : ℤ) + ((s₁.1 + 1 : ℕ) : ℤ), ?_⟩
              change (π ^ (s₁.1 + 1)) i = (π ^ (s₂.1 - (d₁ - 1) + 1)) j at hval
              rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast, Perm.mul_apply, hval]
              exact Equiv.symm_apply_apply (π ^ (s₂.1 - (d₁ - 1) + 1)) j
            · exfalso; refine hnsc ⟨-((s₁.1 - (d₁ - 1) + 1 : ℕ) : ℤ) + ((s₂.1 + 1 : ℕ) : ℤ), ?_⟩
              change (π ^ (s₁.1 - (d₁ - 1) + 1)) j = (π ^ (s₂.1 + 1)) i at hval
              rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast, Perm.mul_apply, ← hval]
              exact Equiv.symm_apply_apply (π ^ (s₁.1 - (d₁ - 1) + 1)) j
            · have := hinj₂
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (show s₁.1 - (d₁ - 1) + 1 < d₂ by omega)))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (show s₂.1 - (d₁ - 1) + 1 < d₂ by omega)))
                hval
              ext; omega⟩
      have hv_lt : ∀ (s : Fin ((d₁ - 1) + (d₂ - 1))) (hs1 : s.1 < d₁ - 1),
          (v s).1 = (π ^ (s.1 + 1)) i := fun s hs1 ↦
        congrArg Subtype.val (dite_eq_left hs1)
      have hv_ge : ∀ (s : Fin ((d₁ - 1) + (d₂ - 1))) (hs1 : ¬ s.1 < d₁ - 1),
          (v s).1 = (π ^ (s.1 - (d₁ - 1) + 1)) j := fun s hs1 ↦
        congrArg Subtype.val (dite_eq_right hs1)
      have h0₁ : embedOnePoint i hd₁ (v₁Of v) ⟨0, by omega⟩ = i := by simp [embedOnePoint]
      have h0₂ : embedOnePoint j hd₂ (v₂Of v) ⟨0, by omega⟩ = j := by simp [embedOnePoint]
      refine ⟨v, (restricts_twoCyclesPermOn_iff (by omega) (by omega) _ _ (hdisj_c v) π).mpr
        ⟨?_, ?_, ?_, fun r ↦ ?_, fun r ↦ ?_⟩⟩
      · rwa [h0₁, h0₂]
      · rwa [h0₁]
      · rwa [h0₂]
      · rw [h0₁]; have hr_lt := r.2
        change (π ^ r.1) i = if h0 : r.1 = 0 then i else (v₁Of v ⟨r.1 - 1, by omega⟩).1
        split_ifs with hr0
        · simp [hr0]
        · have hs_lt : (⟨r.1 - 1, by omega⟩ : Fin ((d₁ - 1) + (d₂ - 1))).1 < d₁ - 1 := by
            change r.1 - 1 < d₁ - 1; omega
          rw [hv₁_val, hv_lt _ hs_lt]
          exact congrArg (fun m ↦ (π ^ m) i) (show r.1 = (r.1 - 1) + 1 by omega)
      · rw [h0₂]; have hr_lt := r.2
        change (π ^ r.1) j = if h0 : r.1 = 0 then j else (v₂Of v ⟨r.1 - 1, by omega⟩).1
        split_ifs with hr0
        · simp [hr0]
        · have hs_ge : ¬ (⟨(d₁ - 1) + (r.1 - 1), by omega⟩ :
              Fin ((d₁ - 1) + (d₂ - 1))).1 < d₁ - 1 := by
            change ¬ ((d₁ - 1) + (r.1 - 1) < d₁ - 1); omega
          rw [hv₂_val, hv_ge _ hs_ge]
          exact congrArg (fun m ↦ (π ^ m) j)
            (show r.1 = (d₁ - 1) + (r.1 - 1) - (d₁ - 1) + 1 by omega)
  rw [← hunion, Finset.card_biUnion hdisj]
  have hfib_card : ∀ v : Emb, (fiber v).card = (n - (d₁ + d₂)).factorial := by
    intro v
    have hSc : (Finset.univ.map (embedOnePoint i hd₁ (v₁Of v)) ∪
        Finset.univ.map (embedOnePoint j hd₂ (v₂Of v))).card = d₁ + d₂ := by
      rw [Finset.card_union_of_disjoint (hdisj_c v), Finset.card_map, Finset.card_map,
        Finset.card_fin, Finset.card_fin]
    exact card_perm_restrict_eq _ hSc _
  dsimp only [Emb]
  simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
    card_subtype_ne_two hij, Fintype.card_fin, smul_eq_mul]
  have hsub : (n - 2) - ((d₁ - 1) + (d₂ - 1)) = n - (d₁ + d₂) := by omega
  have hfact := descFactorial_mul_factorial_eq (show (d₁ - 1) + (d₂ - 1) ≤ n - 2 by omega)
  rwa [hsub] at hfact

/-- **Kernel 3**: Number of `π : Perm (Fin n)` with `¬ π.SameCycle i j`, `minimalPeriod π i = d`,
`minimalPeriod π j = l`, and `(π ^ t) j = y` equals `(n - 3)!` whenever `i, j, y` are pairwise
distinct, `1 ≤ d`, `1 ≤ t < l`, and `d + l ≤ n`. -/
theorem card_perm_not_sameCycle_minimalPeriod_and_pow_eq {n d l t : ℕ} {i j y : Fin n}
    (hij : i ≠ j) (hiy : i ≠ y) (hjy : j ≠ y) (hd : 1 ≤ d) (ht : 1 ≤ t) (htl : t < l)
    (hsum : d + l ≤ n) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦
      ¬ π.SameCycle i j ∧ minimalPeriod π i = d ∧ minimalPeriod π j = l ∧ (π ^ t) j = y).card =
      (n - 3).factorial := by
  classical
  let Emb := Fin ((d - 1) + (l - 2)) ↪ {x : Fin n // x ≠ i ∧ x ≠ j ∧ x ≠ y}
  let v₁Of : Emb → Fin (d - 1) ↪ {x : Fin n // x ≠ i} := fun v ↦
    ⟨fun s ↦ ⟨(v ⟨s.1, by omega⟩).1, (v ⟨s.1, by omega⟩).2.1⟩, fun s₁ s₂ h ↦ by
      have hv := congrArg Subtype.val h; dsimp only [] at hv
      have := congrArg Fin.val (v.injective (Subtype.ext hv)); dsimp only [] at this; ext; omega⟩
  let v₂Of : Emb → Fin (l - 2) ↪ {x : Fin n // x ≠ j ∧ x ≠ y} := fun v ↦
    ⟨fun s ↦ ⟨(v ⟨(d - 1) + s.1, by omega⟩).1, (v ⟨(d - 1) + s.1, by omega⟩).2.2⟩,
      fun s₁ s₂ h ↦ by
        have hv := congrArg Subtype.val h; dsimp only [] at hv
        have := congrArg Fin.val (v.injective (Subtype.ext hv)); dsimp only [] at this; ext; omega⟩
  have hv₁_val : ∀ (v : Emb) (s : Fin (d - 1)), (v₁Of v s).1 = (v ⟨s.1, by omega⟩).1 :=
    fun _ _ ↦ rfl
  have hv₂_val : ∀ (v : Emb) (s : Fin (l - 2)),
      (v₂Of v s).1 = (v ⟨(d - 1) + s.1, by omega⟩).1 := fun _ _ ↦ rfl
  have hdisj_c : ∀ v : Emb, _root_.Disjoint (Finset.univ.map (embedOnePoint i hd (v₁Of v)))
      (Finset.univ.map (embedTwoPoints j y hjy t ht htl (v₂Of v))) := by
    intro v; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨r₂, _, h12⟩
    have h12' : (if h0 : r₁.1 = 0 then i else (v₁Of v ⟨r₁.1 - 1, by omega⟩).1) =
        (match idxTwo t ht htl r₂ with
          | Sum.inl 0 => j
          | Sum.inl 1 => y
          | Sum.inr s => (v₂Of v s).1) := h12.symm
    unfold idxTwo at h12'
    split_ifs at h12' <;> dsimp only [] at h12'
    · exact hij h12'
    · exact hiy h12'
    · rw [hv₂_val] at h12'; exact (v _).2.1 h12'.symm
    · rw [hv₂_val] at h12'; exact (v _).2.1 h12'.symm
    · rw [hv₁_val] at h12'; exact (v _).2.2.1 h12'
    · rw [hv₁_val] at h12'; exact (v _).2.2.2 h12'
    · rw [hv₁_val, hv₂_val] at h12'
      have := congrArg Fin.val (v.injective (Subtype.ext h12')); dsimp only [] at this; omega
    · rw [hv₁_val, hv₂_val] at h12'
      have := congrArg Fin.val (v.injective (Subtype.ext h12')); dsimp only [] at this; omega
  let fiber : Emb → Finset (Perm (Fin n)) := fun v ↦
    Finset.univ.filter fun π : Perm (Fin n) ↦
      ∀ x (hx : x ∈ Finset.univ.map (embedOnePoint i hd (v₁Of v)) ∪
          Finset.univ.map (embedTwoPoints j y hjy t ht htl (v₂Of v))),
        π x = (twoCyclesPermOn (embedOnePoint i hd (v₁Of v))
          (embedTwoPoints j y hjy t ht htl (v₂Of v)) (hdisj_c v) ⟨x, hx⟩).1
  have hdisj : ∀ v₁ ∈ (Finset.univ : Finset Emb), ∀ v₂ ∈ (Finset.univ : Finset Emb),
      v₁ ≠ v₂ → _root_.Disjoint (fiber v₁) (fiber v₂) := fun v₁ _ v₂ _ hne ↦
    disjoint_restrictionFiber
      (fun v : Emb ↦ Finset.univ.map (embedOnePoint i hd (v₁Of v)) ∪
        Finset.univ.map (embedTwoPoints j y hjy t ht htl (v₂Of v)))
      (fun v x ↦ (twoCyclesPermOn (embedOnePoint i hd (v₁Of v))
        (embedTwoPoints j y hjy t ht htl (v₂Of v)) (hdisj_c v) x).1)
      hne fun π h1 h2 ↦ by
      have hp1 := (restricts_twoCyclesPermOn_iff (by omega) (by omega) _ _ (hdisj_c v₁) π).mp h1
      have hp2 := (restricts_twoCyclesPermOn_iff (by omega) (by omega) _ _ (hdisj_c v₂) π).mp h2
      have h0₁ : embedOnePoint i hd (v₁Of v₁) ⟨0, by omega⟩ = i := by simp [embedOnePoint]
      have h0₂ : embedOnePoint i hd (v₁Of v₂) ⟨0, by omega⟩ = i := by simp [embedOnePoint]
      refine Embedding.ext fun s ↦ Subtype.ext ?_
      have hs_lt := s.2
      by_cases hs1 : s.1 < d - 1
      · have ha := hp1.2.2.2.1 ⟨s.1 + 1, by omega⟩
        have hb := hp2.2.2.2.1 ⟨s.1 + 1, by omega⟩
        rw [h0₁, embedOnePoint_succ] at ha; rw [h0₂, embedOnePoint_succ] at hb
        rw [hv₁_val] at ha hb
        exact ha.symm.trans hb
      · have ha := hp1.2.2.2.2 (unfillTwo t ht htl ⟨s.1 - (d - 1), by omega⟩)
        have hb := hp2.2.2.2.2 (unfillTwo t ht htl ⟨s.1 - (d - 1), by omega⟩)
        rw [embedTwoPoints_zero, embedTwoPoints_unfillTwo] at ha
        rw [embedTwoPoints_zero, embedTwoPoints_unfillTwo] at hb
        rw [hv₂_val] at ha; rw [hv₂_val] at hb
        have hidx : (⟨(d - 1) + (s.1 - (d - 1)), by omega⟩ : Fin ((d - 1) + (l - 2))) = s := by
          ext; change (d - 1) + (s.1 - (d - 1)) = s.1; omega
        rw [hidx] at ha hb
        exact ha.symm.trans hb
  have hunion : (Finset.univ : Finset Emb).biUnion fiber =
      Finset.univ.filter fun π : Perm (Fin n) ↦
        ¬ π.SameCycle i j ∧ minimalPeriod π i = d ∧ minimalPeriod π j = l ∧ (π ^ t) j = y := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
    constructor
    · rintro ⟨v, hv⟩
      have hp := (restricts_twoCyclesPermOn_iff (by omega) (by omega) _ _ (hdisj_c v) π).mp hv
      have h0₁ : embedOnePoint i hd (v₁Of v) ⟨0, by omega⟩ = i := by simp [embedOnePoint]
      rw [h0₁, embedTwoPoints_zero] at hp
      exact ⟨hp.1, hp.2.1, hp.2.2.1, by simpa [embedTwoPoints_t] using hp.2.2.2.2 ⟨t, htl⟩⟩
    · rintro ⟨hnsc, hper₁, hper₂, hpow_t⟩
      have hinj₁ : Set.InjOn (fun m ↦ (π ^ m) i) (Finset.range d) := by
        intro a ha b hb hab
        rw [Finset.coe_range, Set.mem_Iio] at ha hb; rw [← hper₁] at ha hb
        dsimp only [] at hab; rw [coe_pow, coe_pow] at hab
        exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp hab
      have hinj₂ : Set.InjOn (fun m ↦ (π ^ m) j) (Finset.range l) := by
        intro a ha b hb hab
        rw [Finset.coe_range, Set.mem_Iio] at ha hb; rw [← hper₂] at ha hb
        dsimp only [] at hab; rw [coe_pow, coe_pow] at hab
        exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp hab
      let v : Emb :=
        ⟨fun s ↦
          if hs1 : s.1 < d - 1 then
            have hs_d : s.1 + 1 < d := by omega
            have h0_d : 0 < d := by omega
            ⟨(π ^ (s.1 + 1)) i, ⟨fun hi ↦ by
                have := hinj₁ (Finset.mem_coe.mpr (Finset.mem_range.mpr hs_d))
                  (Finset.mem_coe.mpr (Finset.mem_range.mpr h0_d)) hi; omega,
              fun hj ↦ hnsc ⟨((s.1 + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact hj⟩,
              fun hy ↦
                have hcy : π.SameCycle j y := ⟨(t : ℤ), by rw [zpow_natCast]; exact hpow_t⟩
                hnsc (SameCycle.trans ⟨((s.1 + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact hy⟩
                  hcy.symm)⟩⟩
          else
            have hu_lt := (unfillTwo t ht htl ⟨s.1 - (d - 1), by omega⟩).2
            have h0_l : 0 < l := by omega
            have hu0 : (unfillTwo t ht htl ⟨s.1 - (d - 1), by omega⟩).1 ≠ 0 := by
              unfold unfillTwo; dsimp only []; split_ifs <;> dsimp only [] <;> omega
            have hut : (unfillTwo t ht htl ⟨s.1 - (d - 1), by omega⟩).1 ≠ t := by
              unfold unfillTwo; dsimp only []; split_ifs <;> dsimp only [] <;> omega
            ⟨(π ^ (unfillTwo t ht htl ⟨s.1 - (d - 1), by omega⟩).1) j, ⟨fun hi ↦
                hnsc (SameCycle.trans ⟨-((unfillTwo t ht htl ⟨s.1 - (d - 1), by omega⟩).1 : ℤ), by
                  rw [zpow_neg, zpow_natCast, ← hi]
                  exact Equiv.symm_apply_apply
                    (π ^ (unfillTwo t ht htl ⟨s.1 - (d - 1), by omega⟩).1) j⟩
                  SameCycle.rfl),
              fun hj ↦ hu0 (hinj₂ (Finset.mem_coe.mpr (Finset.mem_range.mpr hu_lt))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr h0_l)) hj),
              fun hy ↦ hut (hinj₂ (Finset.mem_coe.mpr (Finset.mem_range.mpr hu_lt))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr htl)) (hy.trans hpow_t.symm))⟩⟩,
          fun s₁ s₂ h ↦ by
            have hs₁ := s₁.2
            have hs₂ := s₂.2
            have hval := congrArg Subtype.val h; dsimp only [] at hval
            by_cases h1 : s₁.1 < d - 1 <;> by_cases h2 : s₂.1 < d - 1
            · simp only [h1, h2, ↓reduceDIte] at hval
              have hs1_d : s₁.1 + 1 < d := by omega
              have hs2_d : s₂.1 + 1 < d := by omega
              have := hinj₁ (Finset.mem_coe.mpr (Finset.mem_range.mpr hs1_d))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr hs2_d)) hval
              ext; omega
            · simp only [h1, h2, ↓reduceDIte] at hval
              exfalso
              refine hnsc ⟨-((unfillTwo t ht htl ⟨s₂.1 - (d - 1), by omega⟩).1 : ℤ) +
                ((s₁.1 + 1 : ℕ) : ℤ), ?_⟩
              rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast, Perm.mul_apply, hval]
              exact Equiv.symm_apply_apply (π ^ (unfillTwo t ht htl ⟨s₂.1 - (d - 1), by omega⟩).1) j
            · simp only [h1, h2, ↓reduceDIte] at hval
              exfalso
              refine hnsc ⟨-((unfillTwo t ht htl ⟨s₁.1 - (d - 1), by omega⟩).1 : ℤ) +
                ((s₂.1 + 1 : ℕ) : ℤ), ?_⟩
              rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast, Perm.mul_apply, ← hval]
              exact Equiv.symm_apply_apply (π ^ (unfillTwo t ht htl ⟨s₁.1 - (d - 1), by omega⟩).1) j
            · simp only [h1, h2, ↓reduceDIte] at hval
              have hu_eq := hinj₂
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (unfillTwo t ht htl _).2))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (unfillTwo t ht htl _).2)) hval
              unfold unfillTwo at hu_eq; dsimp only [] at hu_eq
              split_ifs at hu_eq <;> dsimp only [] at hu_eq <;> exact Fin.ext (by omega)⟩
      have hv_lt : ∀ (s : Fin ((d - 1) + (l - 2))) (hs1 : s.1 < d - 1),
          (v s).1 = (π ^ (s.1 + 1)) i := fun s hs1 ↦
        congrArg Subtype.val (dite_eq_left hs1)
      have hv_ge : ∀ (s : Fin ((d - 1) + (l - 2))) (hs1 : ¬ s.1 < d - 1),
          (v s).1 = (π ^ (unfillTwo t ht htl ⟨s.1 - (d - 1), by omega⟩).1) j := fun s hs1 ↦
        congrArg Subtype.val (dite_eq_right hs1)
      have h0₁ : embedOnePoint i hd (v₁Of v) ⟨0, by omega⟩ = i := by simp [embedOnePoint]
      refine ⟨v, (restricts_twoCyclesPermOn_iff (by omega) (by omega) _ _ (hdisj_c v) π).mpr
        ⟨?_, ?_, ?_, fun r ↦ ?_, fun r ↦ ?_⟩⟩
      · rwa [h0₁, embedTwoPoints_zero]
      · rwa [h0₁]
      · rwa [embedTwoPoints_zero]
      · rw [h0₁]; have hr_lt := r.2
        change (π ^ r.1) i = if h0 : r.1 = 0 then i else (v₁Of v ⟨r.1 - 1, by omega⟩).1
        split_ifs with hr0
        · simp [hr0]
        · have hs_lt : (⟨r.1 - 1, by omega⟩ : Fin ((d - 1) + (l - 2))).1 < d - 1 := by
            change r.1 - 1 < d - 1; omega
          rw [hv₁_val, hv_lt _ hs_lt]
          exact congrArg (fun m ↦ (π ^ m) i) (show r.1 = (r.1 - 1) + 1 by omega)
      · rw [embedTwoPoints_zero]; have hr_lt := r.2
        simp only [embedTwoPoints, idxTwo, Embedding.coeFn_mk]
        split_ifs with hr0 hrt hrlt
        · simp [hr0]
        · rw [hrt, hpow_t]
        · have hs_ge : ¬ (⟨(d - 1) + (r.1 - 1), by omega⟩ :
              Fin ((d - 1) + (l - 2))).1 < d - 1 := by
            change ¬ ((d - 1) + (r.1 - 1) < d - 1); omega
          dsimp only []; rw [hv₂_val, hv_ge _ hs_ge]; congr 1
          have hsub : (d - 1) + (r.1 - 1) - (d - 1) = r.1 - 1 := by omega
          have hfin : (⟨(d - 1) + (r.1 - 1) - (d - 1), by omega⟩ : Fin (l - 2)) =
              ⟨r.1 - 1, by omega⟩ := Fin.ext hsub
          rw [hfin, unfillTwo_val_of_lt ht htl _ (by change r.1 - 1 < t - 1; omega)]
          congr 1; change r.1 = (r.1 - 1) + 1; omega
        · have hs_ge : ¬ (⟨(d - 1) + (r.1 - 2), by omega⟩ :
              Fin ((d - 1) + (l - 2))).1 < d - 1 := by
            change ¬ ((d - 1) + (r.1 - 2) < d - 1); omega
          dsimp only []; rw [hv₂_val, hv_ge _ hs_ge]; congr 1
          have hsub : (d - 1) + (r.1 - 2) - (d - 1) = r.1 - 2 := by omega
          have hfin : (⟨(d - 1) + (r.1 - 2) - (d - 1), by omega⟩ : Fin (l - 2)) =
              ⟨r.1 - 2, by omega⟩ := Fin.ext hsub
          rw [hfin, unfillTwo_val_of_ge ht htl _ (by change ¬ (r.1 - 2 < t - 1); omega)]
          congr 1; change r.1 = (r.1 - 2) + 2; omega
  rw [← hunion, Finset.card_biUnion hdisj]
  have hfib_card : ∀ v : Emb, (fiber v).card = (n - (d + l)).factorial := by
    intro v
    have hSc : (Finset.univ.map (embedOnePoint i hd (v₁Of v)) ∪
        Finset.univ.map (embedTwoPoints j y hjy t ht htl (v₂Of v))).card = d + l := by
      rw [Finset.card_union_of_disjoint (hdisj_c v), Finset.card_map, Finset.card_map,
        Finset.card_fin, Finset.card_fin]
    exact card_perm_restrict_eq _ hSc _
  dsimp only [Emb]
  simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
    card_subtype_ne_three hij hiy hjy, Fintype.card_fin, smul_eq_mul]
  have hsub : (n - 3) - ((d - 1) + (l - 2)) = n - (d + l) := by omega
  have hfact := descFactorial_mul_factorial_eq (show (d - 1) + (l - 2) ≤ n - 3 by omega)
  rwa [hsub] at hfact

/-- **Kernel 4**: Number of `π : Perm (Fin n)` with `minimalPeriod π i = l`, `(π ^ t) i = j`,
and `(π ^ (2 * t)) i = y` equals `(n - 3)!` whenever `i, j, y` are pairwise distinct,
`1 ≤ t < l ≤ n`, and `l ≠ 2 * t`. -/
theorem card_perm_minimalPeriod_and_two_pow_eq {n l t : ℕ} {i j y : Fin n}
    (hij : i ≠ j) (hiy : i ≠ y) (hjy : j ≠ y) (ht : 1 ≤ t) (htl : t < l) (hl2t : l ≠ 2 * t)
    (hln : l ≤ n) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦
      minimalPeriod π i = l ∧ (π ^ t) i = j ∧ (π ^ (2 * t)) i = y).card =
      (n - 3).factorial := by
  classical
  have hu := two_mul_mod_ne ht htl hl2t
  have hmod_lt : (2 * t) % l < l := Nat.mod_lt _ (by omega)
  let Emb := Fin (l - 3) ↪ {x : Fin n // x ≠ i ∧ x ≠ j ∧ x ≠ y}
  let fiber : Emb → Finset (Perm (Fin n)) := fun v ↦
    Finset.univ.filter fun π : Perm (Fin n) ↦
      ∀ x (hx : x ∈ Finset.univ.map (embedThreePoints i j y hij hiy hjy t ht htl hl2t v)),
        π x = (cyclePermOn (embedThreePoints i j y hij hiy hjy t ht htl hl2t v) ⟨x, hx⟩).1
  have hdisj : ∀ v₁ ∈ (Finset.univ : Finset Emb), ∀ v₂ ∈ (Finset.univ : Finset Emb),
      v₁ ≠ v₂ → _root_.Disjoint (fiber v₁) (fiber v₂) := fun v₁ _ v₂ _ hne ↦
    disjoint_restrictionFiber
      (fun v : Emb ↦ Finset.univ.map (embedThreePoints i j y hij hiy hjy t ht htl hl2t v))
      (fun v x ↦ (cyclePermOn (embedThreePoints i j y hij hiy hjy t ht htl hl2t v) x).1)
      hne fun π h1 h2 ↦ by
      have hp1 := (restricts_cyclePermOn_iff (by omega) _ π).mp h1
      have hp2 := (restricts_cyclePermOn_iff (by omega) _ π).mp h2
      have h0₁ : embedThreePoints i j y hij hiy hjy t ht htl hl2t v₁ ⟨0, by omega⟩ = i := by
        simp [embedThreePoints, idxThree]
      have h0₂ : embedThreePoints i j y hij hiy hjy t ht htl hl2t v₂ ⟨0, by omega⟩ = i := by
        simp [embedThreePoints, idxThree]
      refine Embedding.ext fun s ↦ Subtype.ext ?_
      have hs1 := hp1.2 (unfillThree t ht htl s)
      have hs2 := hp2.2 (unfillThree t ht htl s)
      rw [h0₁] at hs1; rw [h0₂] at hs2
      have he1 := embedThreePoints_unfillThree i j y hij hiy hjy t ht htl hl2t v₁ s
      have he2 := embedThreePoints_unfillThree i j y hij hiy hjy t ht htl hl2t v₂ s
      exact hs1.symm.trans (hs2.trans he2) |>.symm.trans he1 |>.symm
  have hunion : (Finset.univ : Finset Emb).biUnion fiber =
      Finset.univ.filter fun π : Perm (Fin n) ↦
        minimalPeriod π i = l ∧ (π ^ t) i = j ∧ (π ^ (2 * t)) i = y := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
    constructor
    · rintro ⟨v, hv⟩
      have hp := (restricts_cyclePermOn_iff (by omega) _ π).mp hv
      have h0 : embedThreePoints i j y hij hiy hjy t ht htl hl2t v ⟨0, by omega⟩ = i := by
        simp [embedThreePoints, idxThree]
      have ht_eq : embedThreePoints i j y hij hiy hjy t ht htl hl2t v ⟨t, htl⟩ = j := by
        simp [embedThreePoints, idxThree, show t ≠ 0 by omega]
      have hu_eq : embedThreePoints i j y hij hiy hjy t ht htl hl2t v
          ⟨(2 * t) % l, hmod_lt⟩ = y := by
        simp [embedThreePoints, idxThree, hu.1, hu.2]
      have hp1 : minimalPeriod π i = l := by simpa [h0] using hp.1
      have h2t_mod : (π ^ (2 * t)) i = (π ^ ((2 * t) % l)) i := by
        have hper_i : IsPeriodicPt π l i := by
          rw [isPeriodicPt_iff_minimalPeriod_dvd, hp1]
        have h := hper_i.iterate_mod_apply (2 * t)
        rw [← coe_pow, ← coe_pow] at h; exact h.symm
      exact ⟨hp1, by simpa [h0, ht_eq] using hp.2 ⟨t, htl⟩,
        by rw [h2t_mod]; simpa [h0, hu_eq] using hp.2 ⟨(2 * t) % l, hmod_lt⟩⟩
    · rintro ⟨hper, hpow_t, hpow_2t⟩
      have hinj_iter : Set.InjOn (fun m ↦ (π ^ m) i) (Finset.range l) := by
        intro a ha b hb hab
        rw [Finset.coe_range, Set.mem_Iio] at ha hb; rw [← hper] at ha hb
        dsimp only at hab; rw [coe_pow, coe_pow] at hab
        exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp hab
      have hpow_mod : (π ^ ((2 * t) % l)) i = y := by
        have hper_i : IsPeriodicPt π l i := by
          rw [isPeriodicPt_iff_minimalPeriod_dvd, hper]
        have h := hper_i.iterate_mod_apply (2 * t)
        rw [← coe_pow, ← coe_pow] at h; exact h.trans hpow_2t
      let v : Emb :=
        ⟨fun s ↦
          let w := unfillThree t ht htl s
          have hw := unfillThree_ne ht htl hl2t s
          ⟨(π ^ w.1) i, ⟨fun hi ↦ hw.1 (hinj_iter (Finset.mem_coe.mpr (Finset.mem_range.mpr w.2))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hi),
            fun hj ↦ hw.2.1 (hinj_iter (Finset.mem_coe.mpr (Finset.mem_range.mpr w.2))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr htl)) (hj.trans hpow_t.symm)),
            fun hy ↦ hw.2.2 (hinj_iter (Finset.mem_coe.mpr (Finset.mem_range.mpr w.2))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr hmod_lt))
              (hy.trans hpow_mod.symm))⟩⟩,
          fun s₁ s₂ h ↦ by
            have hval := congrArg Subtype.val h; dsimp at hval
            have hw_eq := hinj_iter
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (unfillThree t ht htl s₁).2))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (unfillThree t ht htl s₂).2)) hval
            exact unfillThree_injective ht htl (Fin.ext hw_eq)⟩
      have h0 : embedThreePoints i j y hij hiy hjy t ht htl hl2t v ⟨0, by omega⟩ = i := by
        simp [embedThreePoints, idxThree]
      refine ⟨v, (restricts_cyclePermOn_iff (by omega) _ π).mpr ⟨?_, fun r ↦ ?_⟩⟩
      · rwa [h0]
      · rw [h0]
        have hr_lt := r.2
        by_cases hr0 : r.1 = 0
        · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0; rw [hr_eq]; simp [h0]
        · by_cases hrt : r.1 = t
          · have hr_eq : r = ⟨t, htl⟩ := Fin.ext hrt; rw [hr_eq, hpow_t]
            simp [embedThreePoints, idxThree, show t ≠ 0 by omega]
          · by_cases hru : r.1 = (2 * t) % l
            · have hr_eq : r = ⟨(2 * t) % l, hmod_lt⟩ := Fin.ext hru
              rw [hr_eq, hpow_mod]; simp [embedThreePoints, idxThree, hu.1, hu.2]
            · rcases unfillThreeAux_inv t ((2 * t) % l) ht htl hu.1 hu.2 hmod_lt r hr0 hrt hru
                with ⟨s, hs⟩
              have hs' : unfillThree t ht htl s = r := hs
              conv_rhs => rw [← hs']
              rw [embedThreePoints_unfillThree]
              change (π ^ r.1) i = (π ^ (unfillThree t ht htl s).1) i
              rw [hs']
  rw [← hunion, Finset.card_biUnion hdisj]
  have hfib_card : ∀ v : Emb, (fiber v).card = (n - l).factorial := fun v ↦
    card_perm_restrict_eq
      (Finset.univ.map (embedThreePoints i j y hij hiy hjy t ht htl hl2t v)) (by simp) _
  dsimp only [Emb]
  simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
    card_subtype_ne_three hij hiy hjy, Fintype.card_fin, smul_eq_mul]
  have hsub : (n - 3) - (l - 3) = n - l := by omega
  have hfact := descFactorial_mul_factorial_eq (show l - 3 ≤ n - 3 by omega)
  rwa [hsub] at hfact

end OrbitKernels

end Papers.arxiv_2408_01211
