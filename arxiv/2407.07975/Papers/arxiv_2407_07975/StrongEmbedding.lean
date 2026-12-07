module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Nicolaides, Peter Rowley, "The
   Bruhat Order of a Finite Coxeter Group and Elnitsky Tilings", arXiv:2407.07975,
   https://arxiv.org/abs/2407.07975v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CoxeterPoset.ElnitskyTiling
public import PaperLib.Combinatorics.CoxeterPoset.WeakOrder
public import PaperLib.GroupTheory.Coxeter.TwistedBruhat
public import PaperLib.GroupTheory.Perm.Bruhat
public import TauCeti.GroupTheory.Coxeter.Bruhat
public import TauCeti.GroupTheory.Coxeter.Parabolic
public import TauCeti.GroupTheory.Coxeter.StrongExchange
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Tactic.Group

/-!
# Strong E-Embeddings and Coxeter–Bruhat Foundations

Formalizes Sections 1–3 (Definitions 1.2–1.3, Proposition 1.4, Lemmas 2.1–2.5, Lemma 3.1, and
Proposition 3.2) of Robert Nicolaides and Peter Rowley, *The Bruhat Order of a Finite Coxeter Group
and Elnitsky Tilings* (`arXiv:2407.07975v2`).

## Conventions

In Lean, `Equiv.Perm (Fin n)` acts on the left (`(σ * τ) x = σ (τ x)`), whereas the source paper
writes permutations on the right (`(x)(σ τ) = ((x)σ)τ`). Under left-action multiplication, right
multiplication by a transposition `Equiv.swap a b` (`a < b`) increases Bruhat order iff `w a < w b`
(`perm_bruhatLE_mul_swap_iff`), matching the paper's left-action transpose `(a)w⁻¹ < (b)w⁻¹`
(`perm_bruhatLE_swap_mul_iff`).

## Main declarations

* Section 2 Coxeter/Bruhat background: `bruhatLE_iff_forall_reduced_subword`,
  `bruhatLE_iff_exists_reduced_subword` (Lemma 2.1), `perm_bruhatStep_mul_swap_iff`,
  `perm_bruhatLE_mul_swap_iff`, `perm_bruhatLE_swap_mul_iff` (Lemma 2.2),
  `bruhatStep_mul_reflection_mul`, `bruhatLE_mul_reflection_mul` (Lemma 2.3),
  `parabolic_unique_left_decomp`, `parabolic_unique_right_decomp` (Lemma 2.4),
  `parabolic_proj_bruhatLE`, `minimalRightCosetRep_bruhatLE_of_bruhatLE` (Lemma 2.5),
  `minimalRightCoset_anti`, `isMinimalCosetRep_anti`.
* Disjoint transposition decompositions of involutions: `IsDisjointSwapDecomp`,
  `exists_isDisjointSwapDecomp_of_mul_self`, `swap_mem_of_isDisjointSwapDecomp_iff`,
  `isDisjointSwapDecomp_conj`.
* Strong E-embeddings: `IsStrongEHom`, `IsStrongEEmbedding`, `isStrongEHom_iff_apply_lt`
  (Definition 1.3).
* Main Section 3 results: `bruhatLE_mul_prod_of_disjoint_swaps` (Lemma 3.1),
  `IsStrongEEmbedding.isEEmbedding` (Proposition 3.2), `isStrongEHom_iff_bruhat`, and
  `isStrongEEmbedding_iff_bruhat` (Proposition 1.4).
-/

@[expose] public section

namespace Papers.arxiv_2407_07975

open TauCeti

/-! ### Section 2: Coxeter Group and Bruhat Order Preliminaries -/

section BruhatBackground

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **Lemma 2.1 ((i) ↔ (ii))**: `u ≤_B w` holds if and only if
every reduced word for `w` contains a reduced subword spelling `u`. -/
theorem bruhatLE_iff_forall_reduced_subword {u w : W} :
    cs.BruhatLE u w ↔
      ∀ ω : List B, cs.IsReduced ω → cs.wordProd ω = w →
        ∃ σ : List B, σ.Sublist ω ∧ cs.IsReduced σ ∧ cs.wordProd σ = u := by
  refine ⟨fun h ω _ hprod ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨σ, hσ, hσprod, hσlen⟩ := h.exists_sublist_wordProd_eq_length_eq ω hprod
    exact ⟨σ, hσ, by rw [CoxeterSystem.IsReduced, hσprod, hσlen], hσprod⟩
  · obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced w
    obtain ⟨σ, hσ, -, hσu⟩ := h ω hω hprod.symm
    exact hprod.symm ▸ hσu ▸ cs.bruhatLE_wordProd_of_sublist hω hσ

/-- **Lemma 2.1 ((i) ↔ (iii))**: `u ≤_B w` holds if and only if
some reduced word for `w` contains a reduced subword spelling `u`. -/
theorem bruhatLE_iff_exists_reduced_subword {u w : W} :
    cs.BruhatLE u w ↔
      ∃ ω : List B, cs.IsReduced ω ∧ cs.wordProd ω = w ∧
        ∃ σ : List B, σ.Sublist ω ∧ cs.IsReduced σ ∧ cs.wordProd σ = u := by
  refine ⟨fun h ↦ ?_, fun ⟨ω, hω, hprod, σ, hσ, _, hσu⟩ ↦
    hprod ▸ hσu ▸ cs.bruhatLE_wordProd_of_sublist hω hσ⟩
  obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced w
  exact ⟨ω, hω, hprod.symm, (bruhatLE_iff_forall_reduced_subword cs).mp h ω hω hprod.symm⟩

/-- **Lemma 2.2 (Bruhat step form)**: for `a < b` in
`Fin n`, `w` steps up to `w * Equiv.swap a b` in the Bruhat graph of `TauCeti.permCoxeterSystem n`
if and only if `w a < w b`. -/
theorem perm_bruhatStep_mul_swap_iff {n : ℕ} {w : Equiv.Perm (Fin n)} {a b : Fin n} (hab : a < b) :
    (permCoxeterSystem n).BruhatStep w (w * Equiv.swap a b) ↔ w a < w b :=
  ⟨fun h ↦ (Equiv.Perm.length_mul_swap_gt_iff hab).mp h.length_lt,
    fun h ↦ Equiv.Perm.bruhatStep_permCoxeterSystem_iff.mpr ⟨a, b, hab, h, rfl⟩⟩

/-- **Lemma 2.2 (Bruhat order form)**: for `a < b` in
`Fin n`, `w ≤_B w * Equiv.swap a b` in `TauCeti.permCoxeterSystem n` if and only if `w a < w b`. -/
theorem perm_bruhatLE_mul_swap_iff {n : ℕ} {w : Equiv.Perm (Fin n)} {a b : Fin n} (hab : a < b) :
    (permCoxeterSystem n).BruhatLE w (w * Equiv.swap a b) ↔ w a < w b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ((perm_bruhatStep_mul_swap_iff hab).mpr h).bruhatLE⟩
  have hne : w ≠ w * Equiv.swap a b := fun heq ↦ by
    have h1 : Equiv.swap a b = 1 := mul_left_cancel (heq.symm.trans (mul_one w).symm)
    have ha := congrArg (fun f : Equiv.Perm (Fin n) ↦ f a) h1
    simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at ha
    exact hab.ne' ha
  exact (Equiv.Perm.length_mul_swap_gt_iff hab).mp (h.length_lt_of_ne hne)

/-- **Lemma 2.2 (left-multiplication form)**: for
`a < b` in `Fin n`, `w ≤_B Equiv.swap a b * w` in `TauCeti.permCoxeterSystem n` if and only if
`w⁻¹ a < w⁻¹ b`. -/
theorem perm_bruhatLE_swap_mul_iff {n : ℕ} {w : Equiv.Perm (Fin n)} {a b : Fin n} (hab : a < b) :
    (permCoxeterSystem n).BruhatLE w (Equiv.swap a b * w) ↔ w⁻¹ a < w⁻¹ b := by
  rw [← (permCoxeterSystem n).bruhatLE_inv_iff, mul_inv_rev, Equiv.swap_inv]
  exact perm_bruhatLE_mul_swap_iff hab

/-- **Lemma 2.3 (Bruhat step form)**: if `t` is a reflection
with `u ≤_B u * t` and `v ≤_B t * v`, then `u * v` steps up to `u * t * v` in the Bruhat graph. -/
theorem bruhatStep_mul_reflection_mul {u v t : W} (ht : cs.IsReflection t)
    (hu : cs.BruhatLE u (u * t)) (hv : cs.BruhatLE v (t * v)) :
    cs.BruhatStep (u * v) (u * t * v) := by
  have ht_ne : t ≠ 1 := fun h ↦ by
    have hpos := ht.odd_length.pos
    rw [h, cs.length_one] at hpos
    exact Nat.lt_irrefl 0 hpos
  have hu_lt : cs.length u < cs.length (u * t) :=
    hu.length_lt_of_ne fun heq ↦ ht_ne (mul_left_cancel (heq.symm.trans (mul_one u).symm))
  have hv_lt : cs.length v < cs.length (t * v) :=
    hv.length_lt_of_ne fun heq ↦ ht_ne (mul_right_cancel (heq.symm.trans (one_mul v).symm))
  set r : W := u * t * u⁻¹
  have hr : cs.IsReflection r := ht.conj u
  have hru : r * u = u * t := by simp only [r]; group
  have hr_not_u : r ∉ cs.leftInversions u := fun hmem ↦ by
    have hlt : cs.length (r * u) < cs.length u := (cs.mem_leftInversions.mp hmem).2
    rw [hru] at hlt
    omega
  have ht_not_v : t ∉ cs.leftInversions v := fun hmem ↦ by
    have hlt : cs.length (t * v) < cs.length v := (cs.mem_leftInversions.mp hmem).2
    omega
  have hr_not_v : r ∉ (fun x ↦ u * x * u⁻¹) '' cs.leftInversions v := by
    rintro ⟨x, hx, hrx⟩
    have hxt : x = t := by
      have h' := congrArg (fun z ↦ u⁻¹ * z * u) hrx
      simpa only [r, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h'
    exact ht_not_v (hxt ▸ hx)
  have hr_not_uv : r ∉ cs.leftInversions (u * v) := by
    rw [cs.leftInversions_mul u v, Set.mem_symmDiff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hr_not_u h
    · exact hr_not_v h
  have hnot_lt : ¬ cs.length (r * (u * v)) < cs.length (u * v) :=
    fun hlt ↦ hr_not_uv (cs.mem_leftInversions.mpr ⟨hr, hlt⟩)
  have hne_len : cs.length (r * (u * v)) ≠ cs.length (u * v) := hr.length_mul_right_ne (u * v)
  have huv_lt : cs.length (u * v) < cs.length (u * t * v) := by
    have heq : r * (u * v) = u * t * v := by simp only [r]; group
    rw [← heq]
    omega
  exact cs.bruhatStep_iff.mpr ⟨r, hr, by simp only [r]; group, huv_lt⟩

/-- **Lemma 2.3**: if `t` is a reflection with `u ≤_B u * t`
and `v ≤_B t * v`, then `u * v ≤_B u * t * v`. -/
theorem bruhatLE_mul_reflection_mul {u v t : W} (ht : cs.IsReflection t)
    (hu : cs.BruhatLE u (u * t)) (hv : cs.BruhatLE v (t * v)) :
    cs.BruhatLE (u * v) (u * t * v) :=
  (bruhatStep_mul_reflection_mul cs ht hu hv).bruhatLE

/-- **Lemma 2.4 (left-coset form)**: every `w : W`
factors uniquely as `w = u * v` with `u` a minimal left coset representative of `cs.parabolic J`
and `v ∈ cs.parabolic J`, with additive lengths `ℓ(w) = ℓ(u) + ℓ(v)`. -/
theorem parabolic_unique_left_decomp (J : Set B) (w : W) :
    (∃! p : W × W, cs.IsMinimalCosetRep J p.1 ∧ p.2 ∈ cs.parabolic J ∧ w = p.1 * p.2) ∧
      ∀ u v : W, cs.IsMinimalCosetRep J u → v ∈ cs.parabolic J → w = u * v →
        cs.length w = cs.length u + cs.length v :=
  ⟨cs.existsUnique_isMinimalCosetRep_mul J w,
    fun _ _ hu hv hw ↦ hw ▸ cs.length_mul_of_isMinimalCosetRep hu hv⟩

/-- **Lemma 2.4 (right-coset form)**: every
`w : W` factors uniquely as `w = x * v` with `x ∈ cs.parabolic J` and `v` having no left descent
in `J` (i.e., `v` is a minimal right coset representative), with `ℓ(w) = ℓ(x) + ℓ(v)`. -/
theorem parabolic_unique_right_decomp (J : Set B) (w : W) :
    (∃! p : W × W,
      p.1 ∈ cs.parabolic J ∧ (∀ i ∈ J, ¬ cs.IsLeftDescent p.2 i) ∧ w = p.1 * p.2) ∧
      ∀ x v : W, x ∈ cs.parabolic J → (∀ i ∈ J, ¬ cs.IsLeftDescent v i) → w = x * v →
        cs.length w = cs.length x + cs.length v :=
  ⟨cs.existsUnique_mem_parabolic_mul J w,
    fun _ _ hx hv hw ↦ hw ▸ cs.length_mul_of_forall_not_isLeftDescent hx hv⟩

/-- **Lemma 2.5 (left-coset projection)**:
the projection to minimal left coset representatives preserves Bruhat order. -/
theorem parabolic_proj_bruhatLE (J : Set B) {u v : W} (h : cs.BruhatLE u v) :
    cs.BruhatLE (cs.minimalCosetRep J u) (cs.minimalCosetRep J v) :=
  h.minimalCosetRep J

/-- **Lemma 2.5 (right-coset projection)**:
the projection `cs.minimalRightCosetRep J` to minimal right coset representatives preserves Bruhat
order. -/
theorem minimalRightCosetRep_bruhatLE_of_bruhatLE (J : Set B) {u v : W} (h : cs.BruhatLE u v) :
    cs.BruhatLE (cs.minimalRightCosetRep J u) (cs.minimalRightCosetRep J v) :=
  h.minimalRightCosetRep J

/-- Nested parabolic coset inclusion (right cosets): if `I ⊆ J`, every minimal right coset
representative of `cs.parabolic J` is also a minimal right coset representative of
`cs.parabolic I`. -/
theorem minimalRightCoset_anti {I J : Set B} (hIJ : I ⊆ J) {w : W}
    (hw : ∀ i ∈ J, ¬ cs.IsLeftDescent w i) : ∀ i ∈ I, ¬ cs.IsLeftDescent w i :=
  fun i hi ↦ hw i (hIJ hi)

/-- Nested parabolic coset inclusion (left cosets): if `I ⊆ J`, every minimal left coset
representative of `cs.parabolic J` is also a minimal left coset representative of
`cs.parabolic I`. -/
theorem isMinimalCosetRep_anti {I J : Set B} (hIJ : I ⊆ J) {w : W}
    (hw : cs.IsMinimalCosetRep J w) : cs.IsMinimalCosetRep I w :=
  cs.isMinimalCosetRep_iff.mpr fun i hi ↦ cs.isMinimalCosetRep_iff.mp hw i (hIJ hi)

end BruhatBackground

/-! ### Disjoint Transposition Decompositions of Involutions -/

section DisjointSwapDecomp

/-- A list `ts` of transpositions in `Equiv.Perm (Fin n)` is a **disjoint transposition
decomposition** of `σ` if its product equals `σ`, every entry is a transposition `Equiv.swap a b`
with `a < b`, and the entries are pairwise disjoint. -/
def IsDisjointSwapDecomp {n : ℕ} (σ : Equiv.Perm (Fin n)) (ts : List (Equiv.Perm (Fin n))) : Prop :=
  ts.prod = σ ∧
    (∀ t ∈ ts, ∃ a b : Fin n, a < b ∧ t = Equiv.swap a b) ∧
    ts.Pairwise Equiv.Perm.Disjoint

/-- Definitional unfolding of `IsDisjointSwapDecomp`. -/
theorem isDisjointSwapDecomp_def {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ts : List (Equiv.Perm (Fin n))) :
    IsDisjointSwapDecomp σ ts =
      (ts.prod = σ ∧
        (∀ t ∈ ts, ∃ a b : Fin n, a < b ∧ t = Equiv.swap a b) ∧
        ts.Pairwise Equiv.Perm.Disjoint) :=
  rfl

/-- Characterization of `IsDisjointSwapDecomp`. -/
theorem isDisjointSwapDecomp_iff {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {ts : List (Equiv.Perm (Fin n))} :
    IsDisjointSwapDecomp σ ts ↔
      ts.prod = σ ∧
        (∀ t ∈ ts, ∃ a b : Fin n, a < b ∧ t = Equiv.swap a b) ∧
        ts.Pairwise Equiv.Perm.Disjoint :=
  Iff.rfl

private theorem list_prod_apply_eq_self {n : ℕ} {ts : List (Equiv.Perm (Fin n))} {x : Fin n}
    (h : ∀ t ∈ ts, t x = x) : ts.prod x = x := by
  induction ts with
  | nil => simp
  | cons t rest ih =>
    rw [List.prod_cons, Equiv.Perm.mul_apply,
      ih (fun r hr ↦ h r (List.mem_cons_of_mem t hr)), h t List.mem_cons_self]

private theorem disjoint_swap_apply_left {n : ℕ} {t : Equiv.Perm (Fin n)} {a b : Fin n}
    (hab : a < b) (hdisj : t.Disjoint (Equiv.swap a b)) : t a = a :=
  (hdisj a).resolve_right (by rw [Equiv.swap_apply_left]; exact hab.ne')

private theorem disjoint_swap_apply_right {n : ℕ} {t : Equiv.Perm (Fin n)} {a b : Fin n}
    (hab : a < b) (hdisj : t.Disjoint (Equiv.swap a b)) : t b = b :=
  (hdisj b).resolve_right (by rw [Equiv.swap_apply_right]; exact hab.ne)

private theorem prod_apply_of_swap_mem {n : ℕ} {ts : List (Equiv.Perm (Fin n))}
    (hdisj : ts.Pairwise Equiv.Perm.Disjoint) {a b : Fin n} (hab : a < b)
    (hmem : Equiv.swap a b ∈ ts) : ts.prod a = b ∧ ts.prod b = a := by
  induction ts with
  | nil => simp at hmem
  | cons t rest ih =>
    obtain ⟨ht_disj, hrest_disj⟩ := List.pairwise_cons.mp hdisj
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have ha : rest.prod a = a :=
        list_prod_apply_eq_self fun r hr ↦ disjoint_swap_apply_left hab (ht_disj r hr).symm
      have hb : rest.prod b = b :=
        list_prod_apply_eq_self fun r hr ↦ disjoint_swap_apply_right hab (ht_disj r hr).symm
      simp [List.prod_cons, Equiv.Perm.mul_apply, ha, hb]
    · obtain ⟨ha, hb⟩ := ih hrest_disj hmem'
      have hta : t a = a := disjoint_swap_apply_left hab (ht_disj _ hmem')
      have htb : t b = b := disjoint_swap_apply_right hab (ht_disj _ hmem')
      simp [List.prod_cons, Equiv.Perm.mul_apply, ha, hb, hta, htb]

/-- Uniqueness of the transpositions in a disjoint swap decomposition: for `a < b`,
`Equiv.swap a b` appears in a disjoint swap decomposition `ts` of `σ` if and only if `σ a = b`. -/
theorem swap_mem_of_isDisjointSwapDecomp_iff {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {ts : List (Equiv.Perm (Fin n))} (hts : IsDisjointSwapDecomp σ ts) {a b : Fin n}
    (hab : a < b) : Equiv.swap a b ∈ ts ↔ σ a = b := by
  rcases hts with ⟨rfl, hswaps, hdisj⟩
  refine ⟨fun hmem ↦ (prod_apply_of_swap_mem hdisj hab hmem).1, fun hσa ↦ ?_⟩
  have hne : ts.prod a ≠ a := by rw [hσa]; exact hab.ne'
  have hex : ∃ t ∈ ts, t a ≠ a := by
    by_contra hall
    push Not at hall
    exact hne (list_prod_apply_eq_self hall)
  obtain ⟨t, ht_mem, hta⟩ := hex
  obtain ⟨x, y, hxy, rfl⟩ := hswaps t ht_mem
  have haxy : a = x ∨ a = y := by
    by_contra hnot
    push Not at hnot
    exact hta (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
  obtain ⟨hx, hy⟩ := prod_apply_of_swap_mem hdisj hxy ht_mem
  rcases haxy with rfl | rfl
  · have hyb : y = b := hx.symm.trans hσa
    rwa [hyb] at ht_mem
  · have hxb : x = b := hy.symm.trans hσa
    subst hxb
    exact absurd (hab.trans hxy) (lt_irrefl _)

/-- Every involution `σ` (`σ * σ = 1`) in `Equiv.Perm (Fin n)` admits a disjoint transposition
decomposition `ts`, formed by the swaps `(a, σ a)` over all `a < σ a`. -/
theorem exists_isDisjointSwapDecomp_of_mul_self {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : σ * σ = 1) : ∃ ts : List (Equiv.Perm (Fin n)), IsDisjointSwapDecomp σ ts := by
  have hinv : ∀ x : Fin n, σ (σ x) = x := fun x ↦ by
    have := congrArg (fun f : Equiv.Perm (Fin n) ↦ f x) hσ
    simpa [Equiv.Perm.mul_apply] using this
  let L : List (Fin n) := (List.finRange n).filter (fun a ↦ decide (a < σ a))
  let ts : List (Equiv.Perm (Fin n)) := L.map (fun a ↦ Equiv.swap a (σ a))
  have hL_nodup : L.Nodup := (List.nodup_finRange n).filter _
  have hL_mem : ∀ a : Fin n, a ∈ L ↔ a < σ a := fun a ↦ by
    simp [L]
  have hswaps : ∀ t ∈ ts, ∃ a b : Fin n, a < b ∧ t = Equiv.swap a b := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact ⟨a, σ a, (hL_mem a).mp ha, rfl⟩
  have hdisj : ts.Pairwise Equiv.Perm.Disjoint := by
    rw [List.pairwise_map]
    refine hL_nodup.imp_of_mem ?_
    intro a₁ a₂ ha₁ ha₂ hne x
    have h1 : a₁ < σ a₁ := (hL_mem a₁).mp ha₁
    have h2 : a₂ < σ a₂ := (hL_mem a₂).mp ha₂
    by_cases hx1 : x = a₁
    · subst hx1
      refine Or.inr (Equiv.swap_apply_of_ne_of_ne hne fun h ↦ ?_)
      have h1' : σ a₂ < a₂ := by rw [h, hinv] at h1; exact h1
      exact lt_asymm h2 h1'
    · by_cases hx2 : x = σ a₁
      · subst hx2
        refine Or.inr (Equiv.swap_apply_of_ne_of_ne (fun h ↦ ?_) (σ.injective.ne hne))
        have h2' : σ a₁ < a₁ := by rw [← h, hinv] at h2; exact h2
        exact lt_asymm h1 h2'
      · exact Or.inl (Equiv.swap_apply_of_ne_of_ne hx1 hx2)
  refine ⟨ts, ?_, hswaps, hdisj⟩
  refine Equiv.ext fun x ↦ ?_
  rcases lt_trichotomy x (σ x) with hlt | heq | hgt
  · have hmem : Equiv.swap x (σ x) ∈ ts := List.mem_map.mpr ⟨x, (hL_mem x).mpr hlt, rfl⟩
    exact (prod_apply_of_swap_mem hdisj hlt hmem).1
  · rw [← heq]
    refine list_prod_apply_eq_self fun t ht ↦ ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    have hlt : a < σ a := (hL_mem a).mp ha
    refine Equiv.swap_apply_of_ne_of_ne (fun h ↦ ?_) (fun h ↦ ?_)
    · subst h; exact hlt.ne heq
    · have : a = x := by rw [← hinv a, ← h, ← heq]
      subst this; exact hlt.ne heq
  · have hlt : σ x < σ (σ x) := by rw [hinv]; exact hgt
    have hmem : Equiv.swap (σ x) x ∈ ts := by
      refine List.mem_map.mpr ⟨σ x, (hL_mem (σ x)).mpr hlt, ?_⟩
      rw [hinv]
    exact (prod_apply_of_swap_mem hdisj hgt hmem).2

private theorem perm_apply_inv_self {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n) :
    g (g⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]

private theorem conj_swap {n : ℕ} (g : Equiv.Perm (Fin n)) (a b : Fin n) :
    g * Equiv.swap a b * g⁻¹ = Equiv.swap (g a) (g b) := by
  refine Equiv.ext fun x ↦ ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : x = g a
  · subst h1; simp
  · by_cases h2 : x = g b
    · subst h2; simp
    · have h1' : g⁻¹ x ≠ a := fun h ↦ h1 (by rw [← h, perm_apply_inv_self])
      have h2' : g⁻¹ x ≠ b := fun h ↦ h2 (by rw [← h, perm_apply_inv_self])
      rw [Equiv.swap_apply_of_ne_of_ne h1' h2', perm_apply_inv_self,
        Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem list_prod_map_conj {n : ℕ} (g : Equiv.Perm (Fin n))
    (ts : List (Equiv.Perm (Fin n))) :
    (ts.map (fun t ↦ g * t * g⁻¹)).prod = g * ts.prod * g⁻¹ := by
  induction ts with
  | nil => simp
  | cons t rest ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
    group

/-- Conjugating a disjoint swap decomposition of `σ` by `g : Equiv.Perm (Fin n)` yields a disjoint
swap decomposition of `g * σ * g⁻¹`. -/
theorem isDisjointSwapDecomp_conj {n : ℕ} {σ : Equiv.Perm (Fin n)} {ts : List (Equiv.Perm (Fin n))}
    (hts : IsDisjointSwapDecomp σ ts) (g : Equiv.Perm (Fin n)) :
    IsDisjointSwapDecomp (g * σ * g⁻¹) (ts.map (fun t ↦ g * t * g⁻¹)) := by
  rcases hts with ⟨rfl, hswaps, hdisj⟩
  refine ⟨list_prod_map_conj g ts, ?_, ?_⟩
  · intro t' ht'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨a, b, hab, rfl⟩ := hswaps t ht
    rw [conj_swap]
    rcases lt_or_gt_of_ne (g.injective.ne hab.ne) with hlt | hgt
    · exact ⟨g a, g b, hlt, rfl⟩
    · exact ⟨g b, g a, hgt, Equiv.swap_comm (g a) (g b)⟩
  · rw [List.pairwise_map]
    refine hdisj.imp fun {t₁ t₂} h x ↦ ?_
    rcases h (g⁻¹ x) with h1 | h2
    · left
      change g (t₁ (g⁻¹ x)) = x
      rw [h1, perm_apply_inv_self]
    · right
      change g (t₂ (g⁻¹ x)) = x
      rw [h2, perm_apply_inv_self]

end DisjointSwapDecomp

/-! ### Strong E-Embeddings (Definition 1.3), Lemma 3.1, Proposition 3.2, and Proposition 1.4 -/

section StrongEEmbedding

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Helper characterization of simple right-weak cover steps. -/
private theorem rightWeakLE_mul_simple_iff {w : W} {i : B} :
    cs.RightWeakLE w (w * cs.simple i) ↔ cs.length (w * cs.simple i) = cs.length w + 1 := by
  rw [cs.rightWeakLE_iff, inv_mul_cancel_left, cs.length_simple, eq_comm]

/-- The **strong E-homomorphism** condition (the order condition of Definition 1.3 without
injectivity): whenever `w ≤_R w * sᵢ`, right-multiplying `φ w` by every transposition `τ` in a
disjoint transposition decomposition of `φ sᵢ` goes up in the Bruhat order of
`TauCeti.permCoxeterSystem n`. -/
def IsStrongEHom {n : ℕ} (φ : W →* Equiv.Perm (Fin n)) : Prop :=
  ∀ (w : W) (i : B), cs.RightWeakLE w (w * cs.simple i) →
    ∀ ts, IsDisjointSwapDecomp (φ (cs.simple i)) ts →
      ∀ τ ∈ ts, (permCoxeterSystem n).BruhatLE (φ w) (φ w * τ)

/-- Definitional unfolding of `IsStrongEHom`. -/
theorem isStrongEHom_def {n : ℕ} (φ : W →* Equiv.Perm (Fin n)) :
    IsStrongEHom cs φ =
      (∀ (w : W) (i : B), cs.RightWeakLE w (w * cs.simple i) →
        ∀ ts, IsDisjointSwapDecomp (φ (cs.simple i)) ts →
          ∀ τ ∈ ts, (permCoxeterSystem n).BruhatLE (φ w) (φ w * τ)) :=
  rfl

/-- Characterization of `IsStrongEHom`. -/
theorem isStrongEHom_iff {n : ℕ} {φ : W →* Equiv.Perm (Fin n)} :
    IsStrongEHom cs φ ↔
      ∀ (w : W) (i : B), cs.RightWeakLE w (w * cs.simple i) →
        ∀ ts, IsDisjointSwapDecomp (φ (cs.simple i)) ts →
          ∀ τ ∈ ts, (permCoxeterSystem n).BruhatLE (φ w) (φ w * τ) :=
  Iff.rfl

/-- **Definition 1.3 (Strong E-embedding)**: an injective
homomorphism `φ : W →* Equiv.Perm (Fin n)` satisfying `IsStrongEHom cs φ`. -/
def IsStrongEEmbedding {n : ℕ} (φ : W →* Equiv.Perm (Fin n)) : Prop :=
  Function.Injective φ ∧ IsStrongEHom cs φ

/-- Definitional unfolding of `IsStrongEEmbedding`. -/
theorem isStrongEEmbedding_def {n : ℕ} (φ : W →* Equiv.Perm (Fin n)) :
    IsStrongEEmbedding cs φ = (Function.Injective φ ∧ IsStrongEHom cs φ) :=
  rfl

/-- Characterization of `IsStrongEEmbedding`. -/
theorem isStrongEEmbedding_iff {n : ℕ} {φ : W →* Equiv.Perm (Fin n)} :
    IsStrongEEmbedding cs φ ↔ Function.Injective φ ∧ IsStrongEHom cs φ :=
  Iff.rfl

/-- Pointwise characterization of `IsStrongEHom`: `φ` satisfies the strong E-homomorphism condition
if and only if whenever `ℓ(w * sᵢ) = ℓ(w) + 1`, `φ w` preserves the order of every 2-cycle `(a, b)`
(`a < b`) of `φ sᵢ`. -/
theorem isStrongEHom_iff_apply_lt {n : ℕ} {φ : W →* Equiv.Perm (Fin n)} :
    IsStrongEHom cs φ ↔
      ∀ (w : W) (i : B), cs.length (w * cs.simple i) = cs.length w + 1 →
        ∀ a b : Fin n, a < b → φ (cs.simple i) a = b → φ w a < φ w b := by
  refine ⟨fun h w i hlen a b hab hφa ↦ ?_, fun h w i hw ts hts τ hτ ↦ ?_⟩
  · have hmul : φ (cs.simple i) * φ (cs.simple i) = 1 := by
      rw [← map_mul, cs.simple_mul_simple_self, map_one]
    obtain ⟨ts, hts⟩ := exists_isDisjointSwapDecomp_of_mul_self (φ (cs.simple i)) hmul
    have hmem : Equiv.swap a b ∈ ts := (swap_mem_of_isDisjointSwapDecomp_iff hts hab).mpr hφa
    exact (perm_bruhatLE_mul_swap_iff hab).mp
      (h w i ((rightWeakLE_mul_simple_iff cs).mpr hlen) ts hts _ hmem)
  · obtain ⟨a, b, hab, rfl⟩ := hts.2.1 τ hτ
    have hφa : φ (cs.simple i) a = b := (swap_mem_of_isDisjointSwapDecomp_iff hts hab).mp hτ
    exact (perm_bruhatLE_mul_swap_iff hab).mpr
      (h w i ((rightWeakLE_mul_simple_iff cs).mp hw) a b hab hφa)

/-- Transporting `IsStrongEHom` along a `Fin` cardinality cast `finCongr h`. -/
theorem isStrongEHom_permCongr_finCast {n m : ℕ} (h : n = m) {φ : W →* Equiv.Perm (Fin n)} :
    IsStrongEHom cs ((Equiv.permCongrHom (finCongr h)).toMonoidHom.comp φ) ↔ IsStrongEHom cs φ := by
  subst h
  have hid : (Equiv.permCongrHom (finCongr rfl : Fin n ≃ Fin n)).toMonoidHom.comp φ = φ := by
    ext w x; rfl
  rw [hid]

/-- Transporting `IsStrongEEmbedding` along a `Fin` cardinality cast `finCongr h`. -/
theorem isStrongEEmbedding_permCongr_finCast {n m : ℕ} (h : n = m) {φ : W →* Equiv.Perm (Fin n)} :
    IsStrongEEmbedding cs ((Equiv.permCongrHom (finCongr h)).toMonoidHom.comp φ) ↔
      IsStrongEEmbedding cs φ := by
  subst h
  have hid : (Equiv.permCongrHom (finCongr rfl : Fin n ≃ Fin n)).toMonoidHom.comp φ = φ := by
    ext w x; rfl
  rw [hid]

/-- **Lemma 3.1**: if `ts` is a list of
pairwise disjoint transpositions in `Equiv.Perm (Fin n)` such that `w ≤_B w * τ` for every
`τ ∈ ts`, then `w ≤_B w * ts.prod`. -/
theorem bruhatLE_mul_prod_of_disjoint_swaps {n : ℕ} (w : Equiv.Perm (Fin n))
    (ts : List (Equiv.Perm (Fin n)))
    (hswaps : ∀ τ ∈ ts, ∃ a b : Fin n, a < b ∧ τ = Equiv.swap a b)
    (hdisj : ts.Pairwise Equiv.Perm.Disjoint)
    (hle : ∀ τ ∈ ts, (permCoxeterSystem n).BruhatLE w (w * τ)) :
    (permCoxeterSystem n).BruhatLE w (w * ts.prod) := by
  induction ts generalizing w with
  | nil => simpa using (permCoxeterSystem n).bruhatLE_refl w
  | cons τ rest ih =>
    obtain ⟨hτ_disj, hrest_disj⟩ := List.pairwise_cons.mp hdisj
    have h1 : (permCoxeterSystem n).BruhatLE w (w * τ) := hle τ List.mem_cons_self
    have hrest_le : ∀ σ ∈ rest, (permCoxeterSystem n).BruhatLE (w * τ) ((w * τ) * σ) := by
      intro σ hσ
      obtain ⟨a, b, hab, rfl⟩ := hswaps σ (List.mem_cons_of_mem τ hσ)
      have hwab : w a < w b :=
        (perm_bruhatLE_mul_swap_iff hab).mp (hle _ (List.mem_cons_of_mem τ hσ))
      have hτa : τ a = a := disjoint_swap_apply_left hab (hτ_disj _ hσ)
      have hτb : τ b = b := disjoint_swap_apply_right hab (hτ_disj _ hσ)
      exact (perm_bruhatLE_mul_swap_iff hab).mpr
        (by simpa [Equiv.Perm.mul_apply, hτa, hτb] using hwab)
    have h2 := ih (w * τ) (fun σ hσ ↦ hswaps σ (List.mem_cons_of_mem τ hσ)) hrest_disj hrest_le
    rw [List.prod_cons, ← mul_assoc]
    exact h1.trans h2

/-- Strictness companion to Lemma 3.1: when `ts` is nonempty, `w ≠ w * ts.prod`. -/
theorem ne_mul_prod_of_disjoint_swaps_ne_nil {n : ℕ} (w : Equiv.Perm (Fin n))
    {ts : List (Equiv.Perm (Fin n))} (hne : ts ≠ [])
    (hswaps : ∀ τ ∈ ts, ∃ a b : Fin n, a < b ∧ τ = Equiv.swap a b)
    (hdisj : ts.Pairwise Equiv.Perm.Disjoint) : w ≠ w * ts.prod := by
  cases ts with
  | nil => exact absurd rfl hne
  | cons τ rest =>
    obtain ⟨a, b, hab, rfl⟩ := hswaps τ List.mem_cons_self
    intro heq
    have h1 : (Equiv.swap a b :: rest).prod = 1 :=
      mul_left_cancel (heq.symm.trans (mul_one w).symm)
    have ha := (prod_apply_of_swap_mem hdisj hab List.mem_cons_self).1
    rw [h1, Equiv.Perm.coe_one, id_eq] at ha
    exact hab.ne ha

/-- **Proposition 3.2**: every strong
E-embedding of a Coxeter system is an E-embedding. -/
theorem IsStrongEEmbedding.isEEmbedding {cs : CoxeterSystem M W} {n : ℕ}
    {φ : W →* Equiv.Perm (Fin n)} (hφ : IsStrongEEmbedding cs φ) : cs.IsEEmbedding φ := by
  rw [cs.isEEmbedding_iff_length_mul_simple]
  refine ⟨hφ.1, fun w i hlen ↦ ?_⟩
  have hmul : φ (cs.simple i) * φ (cs.simple i) = 1 := by
    rw [← map_mul, cs.simple_mul_simple_self, map_one]
  obtain ⟨ts, hts⟩ := exists_isDisjointSwapDecomp_of_mul_self (φ (cs.simple i)) hmul
  rw [map_mul, ← hts.1]
  exact bruhatLE_mul_prod_of_disjoint_swaps (φ w) ts hts.2.1 hts.2.2
    (hφ.2 w i ((rightWeakLE_mul_simple_iff cs).mpr hlen) ts hts)

/-- **Proposition 1.4 (homomorphism form)**: `φ` satisfies the strong
E-homomorphism condition on simple right-weak covers if and only if it satisfies the corresponding
disjoint-transposition Bruhat condition for every reflection `t` with `w ≤_B w * t`. -/
theorem isStrongEHom_iff_bruhat {n : ℕ} {φ : W →* Equiv.Perm (Fin n)} :
    IsStrongEHom cs φ ↔
      ∀ (w t : W), cs.IsReflection t → cs.BruhatLE w (w * t) →
        ∀ ts, IsDisjointSwapDecomp (φ t) ts →
          ∀ τ ∈ ts, (permCoxeterSystem n).BruhatLE (φ w) (φ w * τ) := by
  refine ⟨fun hφ w t ht hwt ts hts τ hτ ↦ ?_, fun h w i hw ts hts τ hτ ↦
    h w (cs.simple i) (cs.isReflection_simple i) hw.bruhatLE ts hts τ hτ⟩
  obtain ⟨a, b, hab, rfl⟩ := hts.2.1 τ hτ
  have hφt : φ t a = b := (swap_mem_of_isDisjointSwapDecomp_iff hts hab).mp hτ
  rw [perm_bruhatLE_mul_swap_iff hab]
  have ht_ne : t ≠ 1 := fun h1 ↦ by
    have hpos := ht.odd_length.pos
    rw [h1, cs.length_one] at hpos
    exact Nat.lt_irrefl 0 hpos
  have hlt : cs.length w < cs.length (w * t) :=
    hwt.length_lt_of_ne fun heq ↦ ht_ne (mul_left_cancel (heq.symm.trans (mul_one w).symm))
  have hinv : cs.IsRightInversion (w * t) t :=
    ⟨ht, by rwa [mul_assoc, ht.mul_self, mul_one]⟩
  obtain ⟨ω, hω, hωprod⟩ := cs.exists_isReduced (w * t)
  have ht_mem : t ∈ cs.rightInvSeq ω :=
    cs.mem_rightInvSeq_of_isRightInversion ω (hωprod ▸ hinv)
  obtain ⟨j, hj_ris, hjt⟩ := List.mem_iff_getElem.mp ht_mem
  have hj : j < ω.length := by rwa [cs.length_rightInvSeq] at hj_ris
  set i : B := ω[j]
  set u : W := cs.wordProd (ω.take j)
  set v : W := (cs.wordProd (ω.drop (j + 1)))⁻¹
  have ht_eq : t = v * cs.simple i * v⁻¹ := by
    have hget := cs.getElem_rightInvSeq ω j hj
    rw [hjt] at hget
    simpa only [v, i, hj, getElem?_pos, Option.map_some, Option.getD_some, inv_inv] using hget
  have hω_split : ω = ω.take j ++ [i] ++ ω.drop (j + 1) := by
    have h1 := (List.take_append_drop j ω).symm
    have h2 : ω.drop j = i :: ω.drop (j + 1) := List.drop_eq_getElem_cons hj
    simpa only [List.append_assoc, List.singleton_append] using h1.trans (by rw [h2])
  have hwt_eq : w * t = u * cs.simple i * v⁻¹ := by
    have hprod := congrArg cs.wordProd hω_split
    rw [← hωprod, cs.wordProd_append, cs.wordProd_append, cs.wordProd_singleton] at hprod
    simpa only [u, v, inv_inv] using hprod
  have hw_eq : w = u * v⁻¹ := by
    calc w = (w * t) * t := by rw [mul_assoc, ht.mul_self, mul_one]
      _ = (u * cs.simple i * v⁻¹) * (v * cs.simple i * v⁻¹) := by rw [hwt_eq, ht_eq]
      _ = u * (cs.simple i * cs.simple i) * v⁻¹ := by group
      _ = u * v⁻¹ := by rw [cs.simple_mul_simple_self, mul_one]
  have hu_step : cs.length (u * cs.simple i) = cs.length u + 1 := by
    have htake : ω.take (j + 1) = ω.take j ++ [i] := by
      have hprefix := congrArg (List.take (j + 1)) hω_split
      have hlen1 : (ω.take j ++ [i]).length = j + 1 := by
        rw [List.length_append, List.length_take_of_le hj.le, List.length_singleton]
      simpa only [List.take_left', hlen1] using hprefix
    have hred1 : cs.IsReduced (ω.take j ++ [i]) := htake ▸ hω.take (j + 1)
    have hred0 : cs.IsReduced (ω.take j) := hω.take j
    have hprod1 : cs.wordProd (ω.take j ++ [i]) = u * cs.simple i := by
      rw [cs.wordProd_append, cs.wordProd_singleton]
    rw [← hprod1, hred1.eq, List.length_append, List.length_singleton, ← hred0.eq]
  have hv_step : cs.length (v * cs.simple i) = cs.length v + 1 := by
    have hdrop : ω.drop j = i :: ω.drop (j + 1) := List.drop_eq_getElem_cons hj
    have hred1 : cs.IsReduced (i :: ω.drop (j + 1)) := hdrop ▸ hω.drop j
    have hred0 : cs.IsReduced (ω.drop (j + 1)) := hω.drop (j + 1)
    have hlen_inv : cs.length (cs.simple i * v⁻¹) = cs.length v⁻¹ + 1 := by
      have hprod1 : cs.wordProd (i :: ω.drop (j + 1)) = cs.simple i * v⁻¹ := by
        rw [cs.wordProd_cons]; simp only [v, inv_inv]
      rw [← hprod1, hred1.eq, List.length_cons, ← hred0.eq]; simp only [v, inv_inv]
    have hinv_eq : (cs.simple i * v⁻¹)⁻¹ = v * cs.simple i := by
      rw [mul_inv_rev, inv_inv, cs.inv_simple]
    rw [← hinv_eq, cs.length_inv, hlen_inv, cs.length_inv]
  have happly := (isStrongEHom_iff_apply_lt cs).mp hφ
  set α : Fin n := (φ v)⁻¹ a
  set β : Fin n := (φ v)⁻¹ b
  have hφα : φ (cs.simple i) α = β := by
    have hconj : φ (cs.simple i) = (φ v)⁻¹ * φ t * φ v := by
      have h1 : cs.simple i = v⁻¹ * t * v := by rw [ht_eq]; group
      rw [h1, map_mul, map_mul, map_inv]
    rw [hconj]
    simp only [α, β, Equiv.Perm.mul_apply, perm_apply_inv_self, hφt]
  have hφβ : φ (cs.simple i) β = α := by
    have hmul : φ (cs.simple i) * φ (cs.simple i) = 1 := by
      rw [← map_mul, cs.simple_mul_simple_self, map_one]
    have hsq := congrArg (fun f : Equiv.Perm (Fin n) ↦ f α) hmul
    simpa only [Equiv.Perm.mul_apply, hφα, Equiv.Perm.coe_one, id_eq] using hsq
  have hαβ : α < β := by
    rcases lt_or_gt_of_ne ((φ v)⁻¹.injective.ne hab.ne) with hlt' | hgt'
    · exact hlt'
    · have hvb : φ v β < φ v α := happly v i hv_step β α hgt' hφβ
      simp only [α, β, perm_apply_inv_self] at hvb
      exact absurd hvb (lt_asymm hab)
  have hu_lt : φ u α < φ u β := happly u i hu_step α β hαβ hφα
  have hwa : φ w a = φ u α := by
    rw [hw_eq, map_mul, map_inv, Equiv.Perm.mul_apply]
  have hwb : φ w b = φ u β := by
    rw [hw_eq, map_mul, map_inv, Equiv.Perm.mul_apply]
  rwa [hwa, hwb]

/-- **Proposition 1.4**:
an embedding `φ : W →* Equiv.Perm (Fin n)` is a strong E-embedding if and only if for every
`w : W` and every reflection `t` with `w ≤_B w * t`, `φ w ≤_B φ w * τ` holds for every
transposition `τ` in a disjoint transposition decomposition of `φ t`. -/
theorem isStrongEEmbedding_iff_bruhat {n : ℕ} {φ : W →* Equiv.Perm (Fin n)} :
    IsStrongEEmbedding cs φ ↔
      Function.Injective φ ∧
        ∀ (w t : W), cs.IsReflection t → cs.BruhatLE w (w * t) →
          ∀ ts, IsDisjointSwapDecomp (φ t) ts →
            ∀ τ ∈ ts, (permCoxeterSystem n).BruhatLE (φ w) (φ w * τ) :=
  and_congr_right fun _ ↦ isStrongEHom_iff_bruhat cs

end StrongEEmbedding

end Papers.arxiv_2407_07975
