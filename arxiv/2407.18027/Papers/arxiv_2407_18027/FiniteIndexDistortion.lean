module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarek Kędra, Assaf Libman, "Are free groups
   of different ranks bi-invariantly quasi-isometric?", arXiv:2407.18027,
   https://arxiv.org/abs/2407.18027, DOI: https://doi.org/10.1017/s0017089524000429. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18027.BiInvariantWordMetric
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Index

import Papers.arxiv_2407_18027.LittleCountingQuasimorphism

/-!
# Distortion of Proper Finite-Index Subgroups and the Infinite-Rank Dihedral Kernel

Formalization of Proposition 3.4 and Remark 3.7
from Kędra and Libman, *Are free groups of different ranks bi-invariantly quasi-isometric?*,
under standard Lean axioms:

- **Standard generating set & free-group conjugacy/centralizer lemmas**: `stdGenSet`,
  `normalClosure_stdGenSet`, `not_isConj_inv_of_ne_one`, and
  `mem_zpowers_of_commute_of_pow_mul_pow`.
- **Proposition 3.4**: `not_isQuasiIsometricEmbedding_of_finiteIndex_ne_top`
  and `not_isQuasiIsometricEmbedding_stdGenSet_of_finiteIndex_ne_top` showing that any homomorphism
  $\mathbb{F}_m \to \mathbb{F}_n$ ($n \ge 2$) onto a proper finite-index subgroup is distorted.
- **Remark 3.7**: the kernel `dihedralKernel` of the canonical quotient
  $\mathbb{F}_2 \to \mathbb{Z}_2 * \mathbb{Z}_2$ is an infinitely generated free group whose
  inclusion into $\mathbb{F}_2$ is $2$-quasi-surjective yet distorted with respect to the
  conjugation closure of $\{a^2, b^2\}$.
-/

public section

namespace Papers.arxiv_2407_18027

open Filter Function Set Monoid
open scoped NNReal Pointwise

/-! ### Standard Generating Set and Free-Group Centralizer / Inverse Lemmas -/

section FreeGroupPrelims

/-- The standard generating set $\{s_a : a \in \alpha\}$ of `FreeGroup α`. -/
@[expose] def stdGenSet (α : Type*) : Set (FreeGroup α) := Set.range FreeGroup.of

/-- Definitional unfolding of `stdGenSet`. -/
theorem stdGenSet_def (α : Type*) : stdGenSet α = Set.range FreeGroup.of := rfl

/-- Membership characterization for `stdGenSet α`. -/
@[simp, grind =]
theorem mem_stdGenSet_iff {α : Type*} {x : FreeGroup α} :
    x ∈ stdGenSet α ↔ ∃ a : α, FreeGroup.of a = x := Iff.rfl

/-- `stdGenSet α` is finite whenever `α` is finite. -/
theorem finite_stdGenSet (α : Type*) [Finite α] : (stdGenSet α).Finite :=
  Set.finite_range FreeGroup.of

/-- The standard generating set normally generates `FreeGroup α`. -/
theorem normalClosure_stdGenSet (α : Type*) : Subgroup.normalClosure (stdGenSet α) = ⊤ := by
  rw [eq_top_iff]; intro g _
  have hmem : ∀ w : FreeGroup α, w ∈ Subgroup.normalClosure (stdGenSet α) := fun w ↦
    FreeGroup.induction_on w (one_mem _) (fun a ↦ Subgroup.subset_normalClosure ⟨a, rfl⟩)
      (fun _ ha ↦ inv_mem ha) (fun _ _ hx hy ↦ mul_mem hx hy)
  exact hmem g

private lemma isConj_iff_exists_mul_inv' {G : Type*} [Group G] (x y : G) :
    IsConj x y ↔ ∃ u : G, u * x * u⁻¹ = y := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨(u : G), mul_inv_eq_iff_eq_mul.mpr hu⟩, fun ⟨u, h⟩ ↦ ?_⟩
  subst h; exact ⟨⟨u, u⁻¹, mul_inv_cancel u, inv_mul_cancel u⟩, by simp [SemiconjBy, mul_assoc]⟩

/-- No non-identity element of a free group is conjugate to its inverse. -/
theorem not_isConj_inv_of_ne_one {α : Type*} {g : FreeGroup α} (hg : g ≠ 1) : ¬ IsConj g g⁻¹ := by
  classical
  intro hconj
  let g₀ := FreeGroup.mk (FreeGroup.reduceCyclically g.toWord)
  let cg := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator g.toWord)
  have hgc : FreeGroup.IsCyclicallyReduced g₀.toWord := by
    have hgc_word : g₀.toWord = FreeGroup.reduceCyclically g.toWord :=
      (FreeGroup.reduceCyclically.isCyclicallyReduced
        FreeGroup.isReduced_toWord).isReduced.reduce_eq
    rw [hgc_word]; exact FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hcg : cg * g₀ * cg⁻¹ = g := by
    rw [← FreeGroup.mk_toWord (x := g),
      ← FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically g.toWord,
      ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
  have hg₀1 : g₀ ≠ 1 := fun h0 ↦ hg (by rw [← hcg, h0]; group)
  obtain ⟨u, hu⟩ := (isConj_iff_exists_mul_inv' g g⁻¹).mp hconj
  have hu₀ : (cg⁻¹ * u * cg) * g₀ * (cg⁻¹ * u * cg)⁻¹ = g₀⁻¹ := by
    have h1 : g₀ = cg⁻¹ * g * cg := by rw [← hcg]; group
    rw [h1]
    calc (cg⁻¹ * u * cg) * (cg⁻¹ * g * cg) * (cg⁻¹ * u * cg)⁻¹
        = cg⁻¹ * (u * g * u⁻¹) * cg := by group
      _ = cg⁻¹ * g⁻¹ * cg := by rw [hu]
      _ = (cg⁻¹ * g * cg)⁻¹ := by group
  let ψ := Group.homogenizeQuasimorphism (littleCountingQuasimorphism g₀)
  have hψ : Group.IsHomogeneousQuasimorphism ψ :=
    (isQuasimorphismWith_two_littleCountingQuasimorphism
      hg₀1).isQuasimorphism.isHomogeneousQuasimorphism_homogenizeQuasimorphism
  have hψg₀ : ψ g₀ = 1 := homogenize_littleCountingQuasimorphism_self hg₀1 hgc
  have h1 : ψ ((cg⁻¹ * u * cg) * g₀ * (cg⁻¹ * u * cg)⁻¹) = ψ g₀⁻¹ := congrArg ψ hu₀
  rw [hψ.map_conj, hψ.2.map_inv, hψg₀] at h1
  norm_num at h1

private lemma isReduced_of_forall_snd_true {α : Type*} {L : List (α × Bool)}
    (h : ∀ p ∈ L, p.2 = true) : FreeGroup.IsReduced L := by
  rw [FreeGroup.IsReduced, List.isChain_iff_getElem]; intro i hi _
  rw [h L[i] (List.getElem_mem (by omega)), h L[i + 1] (List.getElem_mem (by omega))]

private lemma toWord_of_pow {α : Type*} [DecidableEq α] (x : α) (k : ℕ) :
    (FreeGroup.of x ^ k).toWord = List.replicate k (x, true) := by
  have hmk : FreeGroup.of x ^ k = FreeGroup.mk (List.replicate k (x, true)) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', List.replicate_succ]; exact congrArg (FreeGroup.of x * ·) ih
  rw [hmk, FreeGroup.toWord_mk, FreeGroup.reduce_replicate]

private lemma toWord_of_pow_mul_of_pow {α : Type*} [DecidableEq α] (x y : α) (k ℓ : ℕ) :
    (FreeGroup.of x ^ k * FreeGroup.of y ^ ℓ).toWord =
      List.replicate k (x, true) ++ List.replicate ℓ (y, true) := by
  have hmk : FreeGroup.of x ^ k * FreeGroup.of y ^ ℓ =
      FreeGroup.mk (List.replicate k (x, true) ++ List.replicate ℓ (y, true)) := by
    rw [← FreeGroup.mul_mk]; congr 1
    · rw [← FreeGroup.mk_toWord (x := FreeGroup.of x ^ k), toWord_of_pow]
    · rw [← FreeGroup.mk_toWord (x := FreeGroup.of y ^ ℓ), toWord_of_pow]
  have hred : FreeGroup.IsReduced (List.replicate k (x, true) ++ List.replicate ℓ (y, true)) :=
    isReduced_of_forall_snd_true fun p hp ↦ by
      rcases List.mem_append.mp hp with hp | hp <;> simp [List.mem_replicate.mp hp]
  rw [hmk, FreeGroup.toWord_mk, hred.reduce_eq]

private lemma isReduced_append_of_not_cancel {α : Type*} {L₁ L₂ : List (α × Bool)}
    (h₁ : FreeGroup.IsReduced L₁) (h₂ : FreeGroup.IsReduced L₂)
    (hjoin : ∀ a ∈ L₁.getLast?, ∀ b ∈ L₂.head?, a.1 = b.1 → a.2 = b.2) :
    FreeGroup.IsReduced (L₁ ++ L₂) := by
  rw [FreeGroup.IsReduced, List.isChain_append]; exact ⟨h₁, h₂, hjoin⟩

private lemma not_append_comm_of_replicate_append {α : Type*} {x y : α} (hxy : x ≠ y)
    {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) {L : List (α × Bool)} (hLne : L ≠ [])
    (hLlen : L.length < (List.replicate k (x, true) ++ List.replicate ℓ (y, true)).length) :
    L ++ (List.replicate k (x, true) ++ List.replicate ℓ (y, true)) ≠
      (List.replicate k (x, true) ++ List.replicate ℓ (y, true)) ++ L := by
  set W := List.replicate k (x, true) ++ List.replicate ℓ (y, true)
  have hWlen : W.length = k + ℓ := by simp [W]
  intro heq
  have hpre : L <+: W := by
    refine ⟨W.drop L.length, ?_⟩
    have htake := congrArg (List.take L.length) heq
    rw [List.take_left, List.take_append_of_le_length hLlen.le] at htake
    exact (congrArg (· ++ W.drop L.length) htake).trans (List.take_append_drop _ _)
  have hsuf : L <:+ W := by
    refine ⟨W.take (W.length - L.length), ?_⟩
    have hdrop' : W.drop (W.length - L.length) = L := by
      have h2 := congrArg (List.drop W.length) heq
      rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le hLlen.le, List.nil_append] at h2
      exact h2
    exact (congrArg (W.take (W.length - L.length) ++ ·) hdrop').symm.trans
      (List.take_append_drop (W.length - L.length) W)
  have hL0 : L[0]'(List.length_pos_iff.mpr hLne) = (x, true) := by
    obtain ⟨r, hr⟩ := hpre
    have hW0 : W[0]'(by simp [W]; omega) = (x, true) := by
      rw [List.getElem_append_left (by simp; omega)]; simp
    have h0 := congrArg (fun M : List (α × Bool) ↦ M[0]?) hr
    rw [List.getElem?_append_left (List.length_pos_iff.mpr hLne),
      List.getElem?_eq_getElem (List.length_pos_iff.mpr hLne),
      List.getElem?_eq_getElem (show 0 < W.length by simp [W]; omega), hW0] at h0
    exact Option.some.inj h0
  have hLlast : L[L.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hLne) Nat.one_pos) =
      (y, true) := by
    obtain ⟨q, hq⟩ := hsuf
    have hWlast : W[W.length - 1]'(by simp [W]; omega) = (y, true) := by
      rw [List.getElem_append_right (by simp [W]; omega)]; simp [W]
    have hlen_eq : q.length + L.length = W.length := by
      have := congrArg List.length hq
      simp only [List.length_append] at this
      exact this
    have hLpos : 0 < L.length := List.length_pos_iff.mpr hLne
    have hq_le : q.length ≤ W.length - 1 := by omega
    have hlt1 : W.length - 1 < (q ++ L).length := by
      rw [congrArg List.length hq]; omega
    have hlast := congrArg (fun M : List (α × Bool) ↦ M[W.length - 1]?) hq
    rw [List.getElem?_eq_getElem hlt1,
      List.getElem?_eq_getElem (by omega), hWlast,
      List.getElem_append_right hq_le] at hlast
    have hsub : W.length - 1 - q.length = L.length - 1 := by omega
    simpa [hsub] using hlast
  by_cases hLk : L.length ≤ k
  · obtain ⟨r, hr⟩ := hpre; have htakeL := congrArg (List.take L.length) hr
    rw [List.take_left, List.take_append_of_le_length (by simp; omega), List.take_replicate,
      Nat.min_eq_left hLk] at htakeL
    have hlast' := congrArg (fun M : List (α × Bool) ↦ M[L.length - 1]?) htakeL
    rw [List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_iff.mpr hLne) Nat.one_pos),
      hLlast] at hlast'
    simp [Nat.sub_lt (List.length_pos_iff.mpr hLne) Nat.one_pos, hxy.symm] at hlast'
  · push Not at hLk; obtain ⟨r, hr⟩ := hpre
    have hrlen : L.length + r.length = k + ℓ := by
      have := congrArg List.length hr
      simp only [List.length_append, hWlen] at this
      exact this
    have hRne : r ≠ [] := by rintro rfl; simp at hrlen; omega
    have hR0 : r[0]'(List.length_pos_iff.mpr hRne) = (y, true) := by
      have hdropL := congrArg (List.drop L.length) hr
      rw [List.drop_left, List.drop_append,
        List.drop_eq_nil_of_le (by rw [List.length_replicate]; exact hLk.le),
        List.nil_append, List.drop_replicate] at hdropL
      have h0 := congrArg (fun M : List (α × Bool) ↦ M[0]?) hdropL
      rw [List.getElem?_eq_getElem (List.length_pos_iff.mpr hRne)] at h0
      simp only [List.getElem?_replicate] at h0
      split_ifs at h0 with hpos
      exact Option.some.inj h0
    have hcomm : L ++ r = r ++ L := by
      have heq' : L ++ (L ++ r) = (L ++ r) ++ L := by simpa only [hr] using heq
      rw [List.append_assoc L r L] at heq'; exact List.append_cancel_left heq'
    have h0 := congrArg (fun M : List (α × Bool) ↦ M[0]?) hcomm
    rw [List.getElem?_append_left (List.length_pos_iff.mpr hLne),
      List.getElem?_append_left (List.length_pos_iff.mpr hRne),
      List.getElem?_eq_getElem (List.length_pos_iff.mpr hLne),
      List.getElem?_eq_getElem (List.length_pos_iff.mpr hRne), hL0, hR0] at h0; simp [hxy] at h0

/-- The centralizer of $x^k y^\ell$ ($x \neq y$, $k, \ell \ge 1$) in `FreeGroup α` is the cyclic
subgroup $\langle x^k y^\ell \rangle$. -/
theorem mem_zpowers_of_commute_of_pow_mul_pow {α : Type*} {x y : α} (hxy : x ≠ y)
    {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) {z : FreeGroup α}
    (hcomm : z * (FreeGroup.of x ^ k * FreeGroup.of y ^ ℓ) =
      (FreeGroup.of x ^ k * FreeGroup.of y ^ ℓ) * z) :
    z ∈ Subgroup.zpowers (FreeGroup.of x ^ k * FreeGroup.of y ^ ℓ) := by
  classical
  set g₁ := FreeGroup.of x ^ k * FreeGroup.of y ^ ℓ
  set W := List.replicate k (x, true) ++ List.replicate ℓ (y, true)
  have hg₁_word : g₁.toWord = W := toWord_of_pow_mul_of_pow x y k ℓ
  have hW_red : FreeGroup.IsReduced W := hg₁_word ▸ FreeGroup.isReduced_toWord
  have hW_head : W.head? = some (x, true) := by
    cases k with | zero => omega | succ _ => simp [W, List.replicate_succ]
  have hW_last : W.getLast? = some (y, true) := by
    cases ℓ with
    | zero => omega
    | succ _ => simp only [W, List.replicate_succ', ← List.append_assoc, List.getLast?_concat]
  suffices hmain : ∀ n (z : FreeGroup α), z.toWord.length = n → z * g₁ = g₁ * z →
      z ∈ Subgroup.zpowers g₁ from hmain z.toWord.length z rfl hcomm
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z rfl hcomm
    by_cases hz1 : z = 1
    · subst hz1; exact one_mem _
    · have hzne : z.toWord ≠ [] := by simpa using hz1
      have hcase_no_cancel : ∀ w : FreeGroup α, w.toWord.length = z.toWord.length →
          w * g₁ = g₁ * w → FreeGroup.IsReduced (w.toWord ++ W) → w ∈ Subgroup.zpowers g₁ := by
        intro w hwlen hwcomm hwW_red
        have hwne : w ≠ 1 := fun hw1 ↦ by
          rw [hw1, FreeGroup.toWord_one] at hwlen
          exact hzne (List.length_eq_zero_iff.mp hwlen.symm)
        have hwW_word : (w * g₁).toWord = w.toWord ++ W := by
          rw [FreeGroup.toWord_mul, hg₁_word]; exact hwW_red.reduce_eq
        have hWw_red : FreeGroup.IsReduced (W ++ w.toWord) := by
          refine isReduced_append_of_not_cancel hW_red FreeGroup.isReduced_toWord
            fun a ha b hb hab ↦ ?_
          rw [hW_last, Option.mem_def, Option.some.injEq] at ha; subst ha
          have hlen_eq : (g₁ * w).toWord.length = (w.toWord ++ W).length := by
            rw [← hwcomm, hwW_word]
          rw [FreeGroup.toWord_mul, hg₁_word] at hlen_eq
          rcases List.eq_nil_or_concat W with hWnil | ⟨W', a₀, hW_eq⟩
          · simp [W] at hWnil; omega
          · rcases hL_cons : w.toWord with _ | ⟨b₀, L'⟩
            · simp [hL_cons] at hb
            · simp only [hL_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
              subst hb
              have ha₀ : a₀ = (y, true) := by
                rw [hW_eq, List.concat_eq_append, List.getLast?_append_of_ne_nil _ (by simp),
                  List.getLast?_singleton, Option.some.injEq] at hW_last; exact hW_last
              by_cases hsign : b₀.2 = true
              · exact hsign.symm
              · exfalso
                have hb₀ : b₀ = (y, false) := Prod.ext hab.symm (Bool.eq_false_iff.mpr hsign)
                have hred_lt : (FreeGroup.reduce (W ++ w.toWord)).length <
                    (w.toWord ++ W).length := by
                  have hmk : FreeGroup.mk ((W' ++ [(y, true)]) ++ (y, false) :: L') =
                      FreeGroup.mk (W' ++ L') := by
                    have hstep : FreeGroup.mk [(y, true), (y, false)] = 1 := Quot.sound (by
                      simpa using
                        (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []) (x := y) (b := true)))
                    have hassoc : (W' ++ [(y, true)]) ++ (y, false) :: L' =
                        W' ++ ([(y, true), (y, false)] ++ L') := by simp [List.append_assoc]
                    rw [hassoc, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hstep, one_mul,
                      FreeGroup.mul_mk]
                  calc (FreeGroup.reduce (W ++ w.toWord)).length
                      = (FreeGroup.reduce ((W' ++ [(y, true)]) ++ (y, false) :: L')).length := by
                        rw [hW_eq, List.concat_eq_append, hL_cons, hb₀, ha₀]
                    _ = (FreeGroup.mk (W' ++ L')).toWord.length := by
                      rw [← FreeGroup.toWord_mk, hmk]
                    _ ≤ (W' ++ L').length := by
                        rw [FreeGroup.toWord_mk]; exact FreeGroup.reduce.red.length_le
                    _ < (w.toWord ++ W).length := by
                        rw [hW_eq, List.concat_eq_append, hL_cons]; simp; omega
                omega
        have hWw_word : (g₁ * w).toWord = W ++ w.toWord := by
          rw [FreeGroup.toWord_mul, hg₁_word]; exact hWw_red.reduce_eq
        have hcomm_word : w.toWord ++ W = W ++ w.toWord := by rw [← hwW_word, hwcomm, hWw_word]
        by_cases hle : W.length ≤ w.toWord.length
        · have hpre : W <+: w.toWord := by
            refine ⟨w.toWord.drop W.length, ?_⟩
            have htake := congrArg (List.take W.length) hcomm_word
            rw [List.take_append_of_le_length hle, List.take_left] at htake
            exact (congrArg (· ++ w.toWord.drop W.length) htake).symm.trans
              (List.take_append_drop W.length w.toWord)
          obtain ⟨L', hL'⟩ := hpre; let w' := FreeGroup.mk L'
          have hinf : L' <:+: w.toWord := ⟨W, [], by simp [hL']⟩
          have hw'_word : w'.toWord = L' := by
            rw [FreeGroup.toWord_mk, (FreeGroup.isReduced_toWord.infix hinf).reduce_eq]
          have hw_eq : w = g₁ * w' := by
            calc w = FreeGroup.mk w.toWord := FreeGroup.mk_toWord.symm
              _ = FreeGroup.mk (W ++ L') := by rw [hL']
              _ = FreeGroup.mk W * FreeGroup.mk L' := FreeGroup.mul_mk.symm
              _ = g₁ * w' := by rw [← hg₁_word, FreeGroup.mk_toWord]
          have hw'_len : w'.toWord.length < z.toWord.length := by
            have hlen := congrArg List.length hL'; simp [hw'_word, W] at hlen ⊢; omega
          have hw'_comm : w' * g₁ = g₁ * w' := mul_left_cancel (a := g₁) <| by
            calc g₁ * (w' * g₁) = (g₁ * w') * g₁ := by group
              _ = w * g₁ := by rw [← hw_eq]
              _ = g₁ * w := hwcomm
              _ = g₁ * (g₁ * w') := by rw [hw_eq]
          rw [hw_eq]
          exact mul_mem (Subgroup.mem_zpowers g₁) (ih w'.toWord.length hw'_len w' rfl hw'_comm)
        · push Not at hle
          exact absurd hcomm_word
            (not_append_comm_of_replicate_append hxy hk hℓ (by simpa using hwne) hle)
      by_cases hred_zW : FreeGroup.IsReduced (z.toWord ++ W)
      · exact hcase_no_cancel z rfl hcomm hred_zW
      · have hinv_comm : z⁻¹ * g₁ = g₁ * z⁻¹ := by
          calc z⁻¹ * g₁ = z⁻¹ * (g₁ * z) * z⁻¹ := by group
            _ = z⁻¹ * (z * g₁) * z⁻¹ := by rw [hcomm]
            _ = g₁ * z⁻¹ := by group
        have hinv_len : z⁻¹.toWord.length = z.toWord.length := by
          rw [FreeGroup.toWord_inv, FreeGroup.invRev_length]
        have hlast_z : z.toWord.getLast? = some (x, false) := by
          by_contra hnot; apply hred_zW
          refine isReduced_append_of_not_cancel FreeGroup.isReduced_toWord hW_red
            fun a ha b hb hab ↦ ?_
          rw [hW_head, Option.mem_def, Option.some.injEq] at hb; subst hb
          rcases ha2 : a.2 with _ | _
          · exfalso; apply hnot; have ha_eq : a = (x, false) := Prod.ext hab ha2; rwa [ha_eq] at ha
          · rfl
        rcases List.eq_nil_or_concat z.toWord with hnil | ⟨L₁, a_last, hz_concat⟩
        · exact absurd hnil hzne
        · have ha_last : a_last = (x, false) := by
            rw [hz_concat, List.concat_eq_append, List.getLast?_append_of_ne_nil _ (by simp),
              List.getLast?_singleton, Option.some.injEq] at hlast_z; exact hlast_z
          have hzg1_lt : (z * g₁).toWord.length < z.toWord.length + W.length := by
            have hz_eq : z = FreeGroup.mk L₁ * (FreeGroup.of x)⁻¹ := by
              rw [← FreeGroup.mk_toWord (x := z), hz_concat, ha_last, List.concat_eq_append,
                ← FreeGroup.mul_mk]; rfl
            have hxk : (FreeGroup.of x)⁻¹ * FreeGroup.of x ^ k = FreeGroup.of x ^ (k - 1) := by
              cases k with
              | zero => omega
              | succ k' => rw [pow_succ', ← mul_assoc, inv_mul_cancel, one_mul, Nat.add_sub_cancel]
            have hzg1_eq : z * g₁ =
                FreeGroup.mk L₁ * (FreeGroup.of x ^ (k - 1) * FreeGroup.of y ^ ℓ) := by
              rw [hz_eq]; dsimp only [g₁]
              calc (FreeGroup.mk L₁ * (FreeGroup.of x)⁻¹) *
                  (FreeGroup.of x ^ k * FreeGroup.of y ^ ℓ)
                  = FreeGroup.mk L₁ * (((FreeGroup.of x)⁻¹ * FreeGroup.of x ^ k) *
                      FreeGroup.of y ^ ℓ) := by group
                _ = FreeGroup.mk L₁ * (FreeGroup.of x ^ (k - 1) * FreeGroup.of y ^ ℓ) := by rw [hxk]
            rw [hzg1_eq, FreeGroup.toWord_mul, toWord_of_pow_mul_of_pow, hz_concat,
              List.concat_eq_append]
            calc
              (FreeGroup.reduce ((FreeGroup.mk L₁).toWord ++
                  (List.replicate (k - 1) (x, true) ++ List.replicate ℓ (y, true)))).length
                  ≤ ((FreeGroup.mk L₁).toWord ++
                      (List.replicate (k - 1) (x, true) ++ List.replicate ℓ (y, true))).length :=
                    FreeGroup.reduce.red.length_le
              _ ≤ L₁.length + ((k - 1) + ℓ) := by
                rw [FreeGroup.toWord_mk]; have hredL1 := FreeGroup.reduce.red (L := L₁).length_le
                simp only [List.length_append, List.length_replicate]; omega
              _ < (L₁ ++ [a_last]).length + W.length := by
                simp only [List.length_append, List.length_singleton, W, List.length_replicate]
                omega
          have hhead_z : z.toWord.head? = some (y, false) := by
            by_contra hnot_head
            have hWz_red : FreeGroup.IsReduced (W ++ z.toWord) := by
              refine isReduced_append_of_not_cancel hW_red FreeGroup.isReduced_toWord
                fun a ha b hb hab ↦ ?_
              rw [hW_last, Option.mem_def, Option.some.injEq] at ha; subst ha
              rcases hb2 : b.2 with _ | _
              · exfalso; apply hnot_head
                have hb_eq : b = (y, false) := Prod.ext hab.symm hb2; rwa [hb_eq] at hb
              · rfl
            have hWz_len : (g₁ * z).toWord.length = W.length + z.toWord.length := by
              rw [FreeGroup.toWord_mul, hg₁_word, hWz_red.reduce_eq, List.length_append]
            rw [← hcomm] at hWz_len; omega
          have hred_zinvW : FreeGroup.IsReduced (z⁻¹.toWord ++ W) := by
            refine isReduced_append_of_not_cancel FreeGroup.isReduced_toWord hW_red
              fun a ha b hb hab ↦ ?_
            rw [hW_head, Option.mem_def, Option.some.injEq] at hb; subst hb
            rcases hL_cons : z.toWord with _ | ⟨c₀, L'⟩
            · exact absurd hL_cons hzne
            · simp only [hL_cons, List.head?_cons, Option.some.injEq] at hhead_z; subst hhead_z
              rw [FreeGroup.toWord_inv, hL_cons, FreeGroup.invRev_cons,
                List.getLast?_append_of_ne_nil _ (by simp [FreeGroup.invRev])] at ha
              simp only [FreeGroup.invRev, List.map_cons, Bool.not_false, List.map_nil,
                List.reverse_cons, List.reverse_nil, List.nil_append, List.getLast?_singleton,
                Option.mem_def, Option.some.injEq] at ha
              subst ha; exact absurd hab.symm hxy
          exact inv_mem_iff.mp (hcase_no_cancel z⁻¹ hinv_len hinv_comm hred_zinvW)

end FreeGroupPrelims

/-! ### Proposition 3.4: Distortion of Proper Finite-Index Subgroups -/

section Proposition34

/-- If $g_1 = x^k y^\ell \in H$ ($x \neq y$, $k, \ell \ge 1$), $u \notin H$, and $v \in H$ for
a subgroup $H \le \mathrm{FreeGroup}\;\alpha$, then $\langle u g_1 u^{-1} \rangle$ and
$v \langle g_1 \rangle v^{-1}$ are distinct cyclic subgroups. -/
theorem not_isConj_zpowers_conj_of_not_mem {α : Type*} {x y : α} (hxy : x ≠ y)
    {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) {H : Subgroup (FreeGroup α)}
    (hg₁ : FreeGroup.of x ^ k * FreeGroup.of y ^ ℓ ∈ H)
    {u : FreeGroup α} (hu : u ∉ H) {v : FreeGroup α} (hv : v ∈ H) :
    let g₁ := FreeGroup.of x ^ k * FreeGroup.of y ^ ℓ
    let g₂ := u * g₁ * u⁻¹
    Subgroup.zpowers g₂ ≠ (Subgroup.zpowers g₁).map (MulAut.conj v).toMonoidHom := by
  classical
  dsimp only; set g₁ := FreeGroup.of x ^ k * FreeGroup.of y ^ ℓ; set g₂ := u * g₁ * u⁻¹
  have hg₁_ne : g₁ ≠ 1 := fun h1 ↦ by
    have hlen := congrArg (fun w : FreeGroup α ↦ w.toWord.length) h1
    rw [toWord_of_pow_mul_of_pow, FreeGroup.toWord_one] at hlen; simp at hlen; omega
  intro heq
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Subgroup.mem_map.mp (heq ▸ Subgroup.mem_zpowers g₂)
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hm
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp
    (heq.symm ▸ Subgroup.mem_map.mpr ⟨g₁, Subgroup.mem_zpowers g₁, rfl⟩)
  have hpow_eq : g₁ ^ (1 : ℤ) = g₁ ^ (m * n) := by
    have h1 : v * g₁ * v⁻¹ = v * g₁ ^ (m * n) * v⁻¹ := by
      calc v * g₁ * v⁻¹ = g₂ ^ n := hn.symm
        _ = (v * g₁ ^ m * v⁻¹) ^ n := by rw [hm]
        _ = v * (g₁ ^ m) ^ n * v⁻¹ := by rw [conj_zpow]
        _ = v * g₁ ^ (m * n) * v⁻¹ := by rw [← zpow_mul]
    calc g₁ ^ (1 : ℤ) = v⁻¹ * (v * g₁ * v⁻¹) * v := by group
      _ = v⁻¹ * (v * g₁ ^ (m * n) * v⁻¹) * v := by rw [h1]
      _ = g₁ ^ (m * n) := by group
  have hmn : m * n = 1 := by
    let deg : FreeGroup α →* Multiplicative ℤ := FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd 1)
    have hdeg_g₁ : deg g₁ = Multiplicative.ofAdd ((k + ℓ : ℕ) : ℤ) := by
      dsimp only [g₁, deg]; rw [map_mul, map_pow, map_pow]
      change (Multiplicative.ofAdd (1 : ℤ)) ^ k * (Multiplicative.ofAdd (1 : ℤ)) ^ ℓ = _
      rw [← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]; congr 1; push_cast; ring
    have hdeg := congrArg deg hpow_eq
    rw [map_zpow, map_zpow, hdeg_g₁, ← ofAdd_zsmul, ← ofAdd_zsmul, one_zsmul, zsmul_eq_mul] at hdeg
    have hmul_eq : ((k + ℓ : ℕ) : ℤ) = (m * n) * ((k + ℓ : ℕ) : ℤ) :=
      Multiplicative.ofAdd.injective hdeg
    exact mul_left_cancel₀ (by omega : ((k + ℓ : ℕ) : ℤ) ≠ 0) (by linarith)
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmn with ⟨hm1, _⟩ | ⟨hm1, _⟩
  · rw [hm1, zpow_one] at hm
    have hcomm : (v⁻¹ * u) * g₁ = g₁ * (v⁻¹ * u) := by
      calc (v⁻¹ * u) * g₁ = v⁻¹ * (u * g₁ * u⁻¹) * u := by group
        _ = v⁻¹ * (v * g₁ * v⁻¹) * u := by rw [hm]
        _ = g₁ * (v⁻¹ * u) := by group
    have hvu_H : v⁻¹ * u ∈ H :=
      Subgroup.zpowers_le.mpr hg₁ (mem_zpowers_of_commute_of_pow_mul_pow hxy hk hℓ hcomm)
    apply hu; simpa [mul_assoc] using H.mul_mem hv hvu_H
  · rw [hm1, zpow_neg_one] at hm; apply not_isConj_inv_of_ne_one hg₁_ne
    refine (isConj_iff_exists_mul_inv' g₁ g₁⁻¹).mpr ⟨v⁻¹ * u, ?_⟩
    calc (v⁻¹ * u) * g₁ * (v⁻¹ * u)⁻¹ = v⁻¹ * (u * g₁ * u⁻¹) * v := by group
      _ = v⁻¹ * (v * g₁⁻¹ * v⁻¹) * v := by rw [hm]
      _ = g₁⁻¹ := by group

/-- **Proposition 3.4**: let $\alpha$ be a finite type with
$|\alpha| \ge 2$, and equip $\mathrm{FreeGroup}\;\beta$ and $\mathrm{FreeGroup}\;\alpha$ with
bi-invariant word metrics from normally generating sets $S_\beta$ ($S_\beta$ finite) and
$S_\alpha$. Any homomorphism $\rho : \mathrm{FreeGroup}\;\beta \to^* \mathrm{FreeGroup}\;\alpha$
whose image is a proper subgroup of finite index is not a quasi-isometric embedding. -/
theorem not_isQuasiIsometricEmbedding_of_finiteIndex_ne_top
    {β α : Type*} [Fintype α] (hcard : 2 ≤ Fintype.card α)
    {S_β : Set (FreeGroup β)} (hSβ_fin : S_β.Finite) (hSβ : Subgroup.normalClosure S_β = ⊤)
    {S_α : Set (FreeGroup α)} (hSα : Subgroup.normalClosure S_α = ⊤)
    (ρ : FreeGroup β →* FreeGroup α) (hprop : ρ.range ≠ ⊤) (hfin : ρ.range.FiniteIndex)
    (L C : ℝ) :
    ¬ @Metric.IsQuasiIsometricEmbedding (FreeGroup β) (FreeGroup α)
      (conjWordMetricSpace hSβ).toPseudoMetricSpace
      (conjWordMetricSpace hSα).toPseudoMetricSpace L C ρ := by
  let N : Subgroup (FreeGroup α) := ρ.range.normalCore
  have hN_le : N ≤ ρ.range := Subgroup.normalCore_le ρ.range
  have hN_norm : N.Normal := Subgroup.normalCore_normal ρ.range
  have hN_fin : N.FiniteIndex := Subgroup.finiteIndex_normalCore ρ.range
  have hquot_fin : Finite (FreeGroup α ⧸ N) := inferInstance
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
  let qx : FreeGroup α ⧸ N := QuotientGroup.mk (FreeGroup.of x)
  let qy : FreeGroup α ⧸ N := QuotientGroup.mk (FreeGroup.of y)
  let k : ℕ := orderOf qx
  let ℓ : ℕ := orderOf qy
  have hk : 1 ≤ k := Nat.succ_le_of_lt (orderOf_pos qx)
  have hℓ : 1 ≤ ℓ := Nat.succ_le_of_lt (orderOf_pos qy)
  have hxk_N : FreeGroup.of x ^ k ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact pow_orderOf_eq_one qx
  have hyℓ_N : FreeGroup.of y ^ ℓ ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact pow_orderOf_eq_one qy
  let g₁ : FreeGroup α := FreeGroup.of x ^ k * FreeGroup.of y ^ ℓ
  have hg₁_N : g₁ ∈ N := N.mul_mem hxk_N hyℓ_N
  obtain ⟨u, hu⟩ : ∃ u : FreeGroup α, u ∉ ρ.range := by
    by_contra hall; push Not at hall; exact hprop (eq_top_iff.mpr fun g _ ↦ hall g)
  let g₂ : FreeGroup α := u * g₁ * u⁻¹
  obtain ⟨h₁, hh₁⟩ := hN_le hg₁_N
  obtain ⟨h₂, hh₂⟩ := hN_le (hN_norm.conj_mem g₁ hg₁_N u)
  have hconj_G : IsConj (ρ h₁) (ρ h₂) := by
    rw [hh₁, hh₂]; exact (isConj_iff_exists_mul_inv' g₁ g₂).mpr ⟨u, rfl⟩
  have hnot_conj_H : ∀ w : FreeGroup β,
      Subgroup.zpowers h₂ ≠ (Subgroup.zpowers h₁).map (MulAut.conj w).toMonoidHom := by
    intro w heq
    have hmap := congrArg (Subgroup.map ρ) heq
    rw [MonoidHom.map_zpowers, hh₂, Subgroup.map_map] at hmap
    have hcomp : ρ.comp (MulAut.conj w).toMonoidHom =
        (MulAut.conj (ρ w)).toMonoidHom.comp ρ := by ext z; simp [MulAut.conj_apply]
    rw [hcomp, ← Subgroup.map_map, MonoidHom.map_zpowers, hh₁] at hmap
    exact not_isConj_zpowers_conj_of_not_mem hxy hk hℓ (hN_le hg₁_N) hu ⟨w, rfl⟩ hmap
  obtain ⟨ψ, hψ, hsep⟩ := exists_isHomogeneousQuasimorphism_ne_of_not_isConj_zpowers hnot_conj_H
  let B : ℝ≥0 := hSβ_fin.toFinset.sup (fun s ↦ Real.toNNReal |ψ s|)
  have hB : ∀ s ∈ S_β, |ψ s| ≤ (B : ℝ) := fun s hs ↦ by
    have hcoe : ((Real.toNNReal |ψ s| : ℝ≥0) : ℝ) ≤ (B : ℝ) := NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun s ↦ Real.toNNReal |ψ s|) (hSβ_fin.mem_toFinset.mpr hs))
    rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe
  let _ : PseudoMetricSpace (FreeGroup β) := (conjWordMetricSpace hSβ).toPseudoMetricSpace
  let _ : PseudoMetricSpace (FreeGroup α) := (conjWordMetricSpace hSα).toPseudoMetricSpace
  exact not_isQuasiIsometricEmbedding_of_conj_of_hom
    (isBiInvariantDist_conjWordMetricSpace hSβ) (isBiInvariantDist_conjWordMetricSpace hSα)
    ρ (lipschitzWith_of_isHomogeneousQuasimorphism hSβ hψ B.coe_nonneg hB)
    (isPosHomogeneous_of_isPowerHomogeneous hψ.2) (fun h12 ↦ hsep h12.symm) hconj_G L C

/-- **Proposition 3.4 for standard generating sets**: specialization of
`not_isQuasiIsometricEmbedding_of_finiteIndex_ne_top` to `stdGenSet β` and `stdGenSet α`. -/
theorem not_isQuasiIsometricEmbedding_stdGenSet_of_finiteIndex_ne_top
    {β α : Type*} [Finite β] [Fintype α] (hcard : 2 ≤ Fintype.card α)
    (ρ : FreeGroup β →* FreeGroup α) (hprop : ρ.range ≠ ⊤) (hfin : ρ.range.FiniteIndex)
    (L C : ℝ) :
    ¬ @Metric.IsQuasiIsometricEmbedding (FreeGroup β) (FreeGroup α)
      (conjWordMetricSpace (normalClosure_stdGenSet β)).toPseudoMetricSpace
      (conjWordMetricSpace (normalClosure_stdGenSet α)).toPseudoMetricSpace L C ρ :=
  not_isQuasiIsometricEmbedding_of_finiteIndex_ne_top hcard
    (finite_stdGenSet β) (normalClosure_stdGenSet β) (normalClosure_stdGenSet α) ρ hprop hfin L C

end Proposition34

/-! ### Remark 3.7: The Infinite-Rank Dihedral Kernel -/

section Remark37

/-- The infinite dihedral group $\mathbb{Z}_2 * \mathbb{Z}_2$ realized as the free product
`CoprodI (fun _ : Fin 2 ↦ Multiplicative (ZMod 2))`. -/
abbrev DihedralFreeProd : Type := CoprodI (fun _ : Fin 2 ↦ Multiplicative (ZMod 2))

/-- The canonical quotient homomorphism $\pi : \mathbb{F}_2 \to \mathbb{Z}_2 * \mathbb{Z}_2$
sending the two free generators of `FreeGroup (Fin 2)` to the order-$2$ generators of
`DihedralFreeProd`. -/
def dihedralQuotientHom : FreeGroup (Fin 2) →* DihedralFreeProd :=
  FreeGroup.lift (fun i ↦ CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ZMod 2)))

/-- Definitional unfolding of `dihedralQuotientHom`. -/
theorem dihedralQuotientHom_def :
    dihedralQuotientHom =
      FreeGroup.lift (fun i ↦ CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ZMod 2))) := by
  unfold dihedralQuotientHom; rfl

/-- The kernel $G = \ker(\pi) \le \mathbb{F}_2$ of `dihedralQuotientHom` (Remark 3.7). -/
def dihedralKernel : Subgroup (FreeGroup (Fin 2)) := dihedralQuotientHom.ker

private noncomputable def dihGen0 : DihedralFreeProd :=
  CoprodI.of (i := (0 : Fin 2)) (Multiplicative.ofAdd (1 : ZMod 2))

private noncomputable def dihGen1 : DihedralFreeProd :=
  CoprodI.of (i := (1 : Fin 2)) (Multiplicative.ofAdd (1 : ZMod 2))

private lemma dihGen0_mul_self : dihGen0 * dihGen0 = 1 := by
  dsimp only [dihGen0]; rw [← MonoidHom.map_mul, ← ofAdd_add]
  have h0 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h0, ofAdd_zero, MonoidHom.map_one]

private lemma dihGen1_mul_self : dihGen1 * dihGen1 = 1 := by
  dsimp only [dihGen1]; rw [← MonoidHom.map_mul, ← ofAdd_add]
  have h0 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h0, ofAdd_zero, MonoidHom.map_one]

private lemma dihGen0_inv : dihGen0⁻¹ = dihGen0 := inv_eq_of_mul_eq_one_right dihGen0_mul_self
private lemma dihGen1_inv : dihGen1⁻¹ = dihGen1 := inv_eq_of_mul_eq_one_right dihGen1_mul_self
private lemma dihedralQuotientHom_of_zero : dihedralQuotientHom (FreeGroup.of 0) = dihGen0 := rfl
private lemma dihedralQuotientHom_of_one : dihedralQuotientHom (FreeGroup.of 1) = dihGen1 := rfl

private lemma multiplicative_zmod2_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hval : x.toAdd.val < 2 := ZMod.val_lt x.toAdd
  rcases h : x.toAdd.val with _ | _ | _
  · exact Or.inl (Multiplicative.toAdd.injective (ZMod.val_injective 2 h))
  · exact Or.inr (Multiplicative.toAdd.injective (ZMod.val_injective 2 h))
  · omega

private def zmod2GroupHom {G : Type*} [Group G] (s : G) (hs : s * s = 1) :
    Multiplicative (ZMod 2) →* G where
  toFun x := if x.toAdd = 0 then 1 else s
  map_one' := by simp
  map_mul' x y := by
    rcases multiplicative_zmod2_cases x with rfl | rfl <;>
      rcases multiplicative_zmod2_cases y with rfl | rfl
    · simp
    · simp
    · simp
    · have h11 :
          (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)).toAdd = 0 := by
        decide
      have h10 : ((1 : ZMod 2) = 0) ↔ False := by decide
      simp [h11, h10, hs]

private def permNegBool : Equiv.Perm (ℤ × Bool) where
  toFun p := (-p.1, !p.2)
  invFun p := (-p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp

private def permOneSubBool : Equiv.Perm (ℤ × Bool) where
  toFun p := (1 - p.1, !p.2)
  invFun p := (1 - p.1, !p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma permNegBool_mul_self : permNegBool * permNegBool = 1 := by
  ext p : 1; simp [permNegBool]
private lemma permOneSubBool_mul_self : permOneSubBool * permOneSubBool = 1 := by
  ext p : 1; simp [permOneSubBool]

private noncomputable def dihedralPermHom : DihedralFreeProd →* Equiv.Perm (ℤ × Bool) :=
  CoprodI.lift fun i ↦ match i with
    | ⟨0, _⟩ => zmod2GroupHom permNegBool permNegBool_mul_self
    | ⟨1, _⟩ => zmod2GroupHom permOneSubBool permOneSubBool_mul_self

private lemma dihedralPermHom_dihGen0 : dihedralPermHom dihGen0 = permNegBool := by
  dsimp only [dihedralPermHom, dihGen0]; rw [CoprodI.lift_of]; simp [zmod2GroupHom]

private lemma dihedralPermHom_dihGen1 : dihedralPermHom dihGen1 = permOneSubBool := by
  dsimp only [dihedralPermHom, dihGen1]; rw [CoprodI.lift_of]; simp [zmod2GroupHom]

private lemma dihGen0_ne_one : dihGen0 ≠ 1 := fun h1 ↦ by
  have h := congrArg (fun x ↦ (dihedralPermHom x (0, false)).2) h1
  rw [dihedralPermHom_dihGen0, map_one] at h; simp [permNegBool] at h

private lemma dihGen0_conj_t_zpow (m : ℤ) :
    dihGen0 * (dihGen0 * dihGen1) ^ m * dihGen0 = (dihGen0 * dihGen1) ^ (-m) := by
  have hbase : dihGen0 * (dihGen0 * dihGen1) * dihGen0 = (dihGen0 * dihGen1)⁻¹ := by
    rw [mul_inv_rev, dihGen0_inv, dihGen1_inv]; simp only [← mul_assoc, dihGen0_mul_self, one_mul]
  calc
    dihGen0 * (dihGen0 * dihGen1) ^ m * dihGen0
        = dihGen0 * (dihGen0 * dihGen1) ^ m * dihGen0⁻¹ := by rw [dihGen0_inv]
    _ = (dihGen0 * (dihGen0 * dihGen1) * dihGen0⁻¹) ^ m := by rw [← conj_zpow]
    _ = ((dihGen0 * dihGen1)⁻¹) ^ m := by rw [dihGen0_inv, hbase]
    _ = (dihGen0 * dihGen1) ^ (-m) := by rw [inv_zpow, zpow_neg]

private lemma dihedralFreeProd_cases (d : DihedralFreeProd) :
    (∃ m : ℤ, d = (dihGen0 * dihGen1) ^ m) ∨
    (∃ m : ℤ, d = (dihGen0 * dihGen1) ^ m * dihGen0) := by
  induction d using CoprodI.induction_left with
  | one => exact Or.inl ⟨0, by simp⟩
  | @mul i a _ ihy =>
    fin_cases i
    · rcases multiplicative_zmod2_cases a with rfl | rfl
      · simp only [map_one, one_mul]; exact ihy
      · have h0 : CoprodI.of (i := (0 : Fin 2)) (Multiplicative.ofAdd (1 : ZMod 2)) = dihGen0 := rfl
        nth_rw 1 [h0]
        rcases ihy with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · refine Or.inr ⟨-k, ?_⟩
          calc dihGen0 * (dihGen0 * dihGen1) ^ k
              = (dihGen0 * (dihGen0 * dihGen1) ^ k * dihGen0) * dihGen0 := by
                simp only [mul_assoc, dihGen0_mul_self, mul_one]
            _ = (dihGen0 * dihGen1) ^ (-k) * dihGen0 := by
                rw [dihGen0_conj_t_zpow]
        · exact Or.inl ⟨-k, by rw [← mul_assoc, dihGen0_conj_t_zpow]⟩
    · rcases multiplicative_zmod2_cases a with rfl | rfl
      · simp only [map_one, one_mul]; exact ihy
      · have h1 : CoprodI.of (i := (1 : Fin 2)) (Multiplicative.ofAdd (1 : ZMod 2)) = dihGen1 := rfl
        nth_rw 1 [h1]
        have hs1 : dihGen1 = dihGen0 * (dihGen0 * dihGen1) := by
          simp only [← mul_assoc, dihGen0_mul_self, one_mul]
        rcases ihy with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · refine Or.inr ⟨-(k + 1), ?_⟩
          calc dihGen1 * (dihGen0 * dihGen1) ^ k
              = dihGen0 * ((dihGen0 * dihGen1) ^ (k + 1)) := by
                nth_rw 1 [hs1]; rw [mul_assoc, ← zpow_one_add, add_comm]
            _ = (dihGen0 * (dihGen0 * dihGen1) ^ (k + 1) * dihGen0) * dihGen0 := by
                simp only [mul_assoc, dihGen0_mul_self, mul_one]
            _ = (dihGen0 * dihGen1) ^ (-(k + 1)) * dihGen0 := by rw [dihGen0_conj_t_zpow]
        · refine Or.inl ⟨-(k + 1), ?_⟩
          calc dihGen1 * ((dihGen0 * dihGen1) ^ k * dihGen0)
              = dihGen0 * (dihGen0 * dihGen1) ^ (k + 1) * dihGen0 := by
                nth_rw 1 [hs1]; rw [← mul_assoc, mul_assoc dihGen0, ← zpow_one_add, add_comm]
            _ = (dihGen0 * dihGen1) ^ (-(k + 1)) := dihGen0_conj_t_zpow (k + 1)

mutual
  private def dihTreeWordPos (b : Bool) : ℕ → FreeGroup (Fin 2)
    | 0 => if b then FreeGroup.of 0 else 1
    | 1 => FreeGroup.of 1 * dihTreeWordPos (!b) 0
    | k + 2 => FreeGroup.of 1 * dihTreeWordNeg (!b) k
  termination_by k => 2 * k

  private def dihTreeWordNeg (b : Bool) : ℕ → FreeGroup (Fin 2)
    | k => FreeGroup.of 0 * dihTreeWordPos (!b) (k + 1)
  termination_by k => 2 * k + 3
end

private def dihTreeWord : ℤ × Bool → FreeGroup (Fin 2)
  | (Int.ofNat k, b) => dihTreeWordPos b k
  | (Int.negSucc k, b) => dihTreeWordNeg b k

private lemma dihTreeWord_zero_false : dihTreeWord (0, false) = 1 := by
  simp [dihTreeWord, dihTreeWordPos]
private lemma dihTreeWord_zero_true : dihTreeWord (0, true) = FreeGroup.of 0 := by
  simp [dihTreeWord, dihTreeWordPos]

private lemma dihTreeWord_ofNat_succ (m : ℕ) (b : Bool) :
    dihTreeWord (Int.ofNat (m + 1), b) = FreeGroup.of 1 * dihTreeWord (- (Int.ofNat m), !b) := by
  cases m with
  | zero => simp [dihTreeWord, dihTreeWordPos]
  | succ n =>
    change dihTreeWord (Int.ofNat (n + 2), b) = FreeGroup.of 1 * dihTreeWord (Int.negSucc n, !b)
    simp [dihTreeWord, dihTreeWordPos, dihTreeWordNeg]

private lemma dihTreeWord_neg_ofNat_succ (m : ℕ) (b : Bool) :
    dihTreeWord (- (Int.ofNat (m + 1)), b) =
      FreeGroup.of 0 * dihTreeWord (Int.ofNat (m + 1), !b) := by
  change dihTreeWord (Int.negSucc m, b) = FreeGroup.of 0 * dihTreeWord (Int.ofNat (m + 1), !b)
  simp [dihTreeWord, dihTreeWordNeg]

private def dihRawGen : Fin 2 → ℤ × Bool → FreeGroup (Fin 2)
  | ⟨0, _⟩, p => (dihTreeWord (-p.1, !p.2))⁻¹ * FreeGroup.of 0 * dihTreeWord p
  | ⟨1, _⟩, p => (dihTreeWord (1 - p.1, !p.2))⁻¹ * FreeGroup.of 1 * dihTreeWord p

private def isDihTreeEdge : Fin 2 × (ℤ × Bool) → Prop
  | (⟨0, _⟩, (n, b)) => (n = 0 ∧ b = false) ∨ 0 < n
  | (⟨1, _⟩, (n, _)) => n ≤ 0

private instance instDecidablePredIsDihTreeEdge : DecidablePred isDihTreeEdge := fun p ↦ by
  rcases p with ⟨⟨_ | _ | i, hi⟩, ⟨n, b⟩⟩
  · exact inferInstanceAs (Decidable ((n = 0 ∧ b = false) ∨ 0 < n))
  · exact inferInstanceAs (Decidable (n ≤ 0))
  · omega

private abbrev DihGenIdx : Type := {p : Fin 2 × (ℤ × Bool) // ¬ isDihTreeEdge p}

private instance instInfiniteDihGenIdx : Infinite DihGenIdx :=
  Infinite.of_injective
    (fun m : ℕ ↦ (⟨(0, (- (m : ℤ) - 1, false)), by simp [isDihTreeEdge]; omega⟩ : DihGenIdx))
    (fun m n h ↦ by have h' := congrArg (fun x : DihGenIdx ↦ x.1.2.1) h; simp at h'; omega)

private lemma dihRawGen_eq_one_of_isDihTreeEdge {p : Fin 2 × (ℤ × Bool)} (hp : isDihTreeEdge p) :
    dihRawGen p.1 p.2 = 1 := by
  rcases p with ⟨⟨_ | _ | i, hi⟩, ⟨n, b⟩⟩
  · simp only [isDihTreeEdge] at hp
    rcases hp with ⟨rfl, rfl⟩ | hpos
    · dsimp only [dihRawGen]
      rw [neg_zero, Bool.not_false, dihTreeWord_zero_true, dihTreeWord_zero_false]; group
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
      subst hm; rw [← Int.ofNat_eq_natCast]
      dsimp only [dihRawGen]; rw [dihTreeWord_neg_ofNat_succ, Bool.not_not]; group
  · simp only [isDihTreeEdge] at hp
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 - n = ((m + 1 : ℕ) : ℤ) := ⟨(-n).toNat, by omega⟩
    have hn : - ((m : ℕ) : ℤ) = n := by omega
    rw [← Int.ofNat_eq_natCast] at hm hn
    dsimp only [dihRawGen]; rw [hm, dihTreeWord_ofNat_succ, hn, Bool.not_not]; group
  · omega

private def dihPermStep0 {H : Type*} [Group H] (f : Fin 2 × (ℤ × Bool) → H) :
    Equiv.Perm ((ℤ × Bool) × H) where
  toFun q := ((-q.1.1, !q.1.2), f (0, q.1) * q.2)
  invFun q := ((-q.1.1, !q.1.2), (f (0, (-q.1.1, !q.1.2)))⁻¹ * q.2)
  left_inv q := by simp
  right_inv q := by simp

private def dihPermStep1 {H : Type*} [Group H] (f : Fin 2 × (ℤ × Bool) → H) :
    Equiv.Perm ((ℤ × Bool) × H) where
  toFun q := ((1 - q.1.1, !q.1.2), f (1, q.1) * q.2)
  invFun q := ((1 - q.1.1, !q.1.2), (f (1, (1 - q.1.1, !q.1.2)))⁻¹ * q.2)
  left_inv q := by
    have hsub : 1 - (1 - q.1.1) = q.1.1 := by ring
    simp [hsub]
  right_inv q := by
    have hsub : 1 - (1 - q.1.1) = q.1.1 := by ring
    simp [hsub]

private def dihActionHom {H : Type*} [Group H] (f : Fin 2 × (ℤ × Bool) → H) :
    FreeGroup (Fin 2) →* Equiv.Perm ((ℤ × Bool) × H) :=
  FreeGroup.lift fun i ↦ match i with | ⟨0, _⟩ => dihPermStep0 f | ⟨1, _⟩ => dihPermStep1 f

private lemma dihActionHom_of_zero {H : Type*} [Group H] (f : Fin 2 × (ℤ × Bool) → H)
    (p : ℤ × Bool) (h : H) :
    dihActionHom f (FreeGroup.of 0) (p, h) = ((-p.1, !p.2), f (0, p) * h) := rfl

private lemma dihActionHom_of_one {H : Type*} [Group H] (f : Fin 2 × (ℤ × Bool) → H)
    (p : ℤ × Bool) (h : H) :
    dihActionHom f (FreeGroup.of 1) (p, h) = ((1 - p.1, !p.2), f (1, p) * h) := rfl

private lemma dihActionHom_fst_eq {H : Type*} [Group H] (f : Fin 2 × (ℤ × Bool) → H)
    (x : FreeGroup (Fin 2)) (p : ℤ × Bool) (h : H) :
    (dihActionHom f x (p, h)).1 = dihedralPermHom (dihedralQuotientHom x) p := by
  revert p h
  refine FreeGroup.induction_on x (fun p h ↦ by simp) (fun i p h ↦ ?_) (fun i _ p h ↦ ?_)
    (fun u v ihu ihv p h ↦ ?_)
  · fin_cases i <;> rfl
  · fin_cases i <;> (rw [map_inv, map_inv, map_inv]; rfl)
  · rw [map_mul, Equiv.Perm.mul_apply, map_mul, map_mul, Equiv.Perm.mul_apply]
    have hp : dihActionHom f v (p, h) =
        ((dihActionHom f v (p, h)).1, (dihActionHom f v (p, h)).2) := rfl
    rw [hp, ihu, ihv]

private lemma mem_dihedralKernel_iff_perm_zero (x : FreeGroup (Fin 2)) :
    x ∈ dihedralKernel ↔ dihedralPermHom (dihedralQuotientHom x) (0, false) = (0, false) := by
  change dihedralQuotientHom x = 1 ↔ _
  refine ⟨fun h1 ↦ by rw [h1, map_one, Equiv.Perm.coe_one, id_eq], fun h0 ↦ ?_⟩
  have hstep : dihedralPermHom (dihGen0 * dihGen1) =
      ⟨fun p : ℤ × Bool ↦ (p.1 - 1, p.2), fun p : ℤ × Bool ↦ (p.1 + 1, p.2),
        fun p ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩ := by
    ext p : 1; rw [map_mul, Equiv.Perm.mul_apply, dihedralPermHom_dihGen0, dihedralPermHom_dihGen1]
    simp [permNegBool, permOneSubBool]
  have hnat : ∀ (k : ℕ) (p : ℤ × Bool),
      dihedralPermHom ((dihGen0 * dihGen1) ^ k) p = (p.1 - (k : ℤ), p.2) := by
    intro k; induction k with
    | zero => intro p; simp
    | succ k ih =>
      intro p; rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih, hstep]
      ext
      · simp; omega
      · rfl
  have hzpow : ∀ (m : ℤ) (p : ℤ × Bool),
      dihedralPermHom ((dihGen0 * dihGen1) ^ m) p = (p.1 - m, p.2) := by
    intro m p; rcases m with k | k
    · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat k p
    · rw [zpow_negSucc, map_inv, Equiv.Perm.inv_eq_iff_eq, hnat (k + 1)]; ext <;> simp; omega
  rcases dihedralFreeProd_cases (dihedralQuotientHom x) with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm, hzpow] at h0
    have hm0 : m = 0 := by
      have h1 := congrArg Prod.fst h0; dsimp only at h1; exact (sub_eq_zero.mp h1).symm
    subst hm0; simpa using hm
  · rw [hm, map_mul, Equiv.Perm.mul_apply, dihedralPermHom_dihGen0] at h0
    simp only [permNegBool, Equiv.coe_fn_mk, neg_zero, Bool.not_false] at h0
    rw [hzpow] at h0; have h2 := congrArg Prod.snd h0; simp at h2

private lemma dihTreeWord_eval (p : ℤ × Bool) :
    dihedralPermHom (dihedralQuotientHom (dihTreeWord p)) (0, false) = p := by
  suffices h : ∀ m : ℕ, (∀ p : ℤ × Bool, p.1.natAbs = m →
      dihedralPermHom (dihedralQuotientHom (dihTreeWord p)) (0, false) = p) from
    h p.1.natAbs p rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    rintro ⟨n, b⟩ rfl; rcases n with k | k
    · rcases k with _ | k
      · cases b
        · simp [dihTreeWord_zero_false]
        · simp [dihTreeWord_zero_true, dihedralQuotientHom_of_zero, dihedralPermHom_dihGen0,
            permNegBool]
      · rw [dihTreeWord_ofNat_succ, map_mul, map_mul, Equiv.Perm.mul_apply,
          dihedralQuotientHom_of_one, dihedralPermHom_dihGen1,
          ih ((- (Int.ofNat k)).natAbs) (by simp; omega) (- (Int.ofNat k), !b) rfl]
        simp only [permOneSubBool, Equiv.coe_fn_mk, Bool.not_not]; ext <;> simp; omega
    · have heq : dihTreeWord (Int.negSucc k, b) =
          FreeGroup.of 0 * (FreeGroup.of 1 * dihTreeWord (- (Int.ofNat k), b)) := by
        have h1 : dihTreeWord (Int.negSucc k, b) =
            FreeGroup.of 0 * dihTreeWord (Int.ofNat (k + 1), !b) := by
          simp [dihTreeWord, dihTreeWordNeg]
        rw [h1, dihTreeWord_ofNat_succ, Bool.not_not]
      rw [heq, map_mul, map_mul, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        dihedralQuotientHom_of_zero, dihedralQuotientHom_of_one,
        dihedralPermHom_dihGen0, dihedralPermHom_dihGen1,
        ih ((- (Int.ofNat k)).natAbs) (by simp) (- (Int.ofNat k), b) rfl]
      simp only [permNegBool, permOneSubBool, Equiv.coe_fn_mk]; ext <;> simp; omega

private lemma dihActionHom_treeWord {H : Type*} [Group H] {f : Fin 2 × (ℤ × Bool) → H}
    (hf : ∀ p, isDihTreeEdge p → f p = 1) (p : ℤ × Bool) (h : H) :
    dihActionHom f (dihTreeWord p) ((0, false), h) = (p, h) := by
  suffices hmain : ∀ m : ℕ, (∀ p : ℤ × Bool, p.1.natAbs = m →
      dihActionHom f (dihTreeWord p) ((0, false), h) = (p, h)) from
    hmain p.1.natAbs p rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    rintro ⟨n, b⟩ rfl; rcases n with k | k
    · rcases k with _ | k
      · cases b
        · simp [dihTreeWord_zero_false]
        · have h0e : isDihTreeEdge (0, (0, false)) := by simp [isDihTreeEdge]
          change ((dihActionHom f) (dihTreeWord (0, true))) ((0, false), h) = ((0, true), h)
          rw [dihTreeWord_zero_true, dihActionHom_of_zero, hf _ h0e, one_mul]; ext <;> simp
      · rw [dihTreeWord_ofNat_succ, map_mul, Equiv.Perm.mul_apply,
          ih ((- (Int.ofNat k)).natAbs) (by simp; omega) (- (Int.ofNat k), !b) rfl,
          dihActionHom_of_one, hf _ (by simp [isDihTreeEdge]), one_mul]
        ext
        · simp; omega
        · simp only [Bool.not_not]
        · rfl
    · have heq : dihTreeWord (Int.negSucc k, b) =
          FreeGroup.of 0 * (FreeGroup.of 1 * dihTreeWord (- (Int.ofNat k), b)) := by
        have h1 : dihTreeWord (Int.negSucc k, b) =
            FreeGroup.of 0 * dihTreeWord (Int.ofNat (k + 1), !b) := by
          simp [dihTreeWord, dihTreeWordNeg]
        rw [h1, dihTreeWord_ofNat_succ, Bool.not_not]
      have htree : isDihTreeEdge (0, (1 - (- (Int.ofNat k), b).1, !(- (Int.ofNat k), b).2)) := by
        simp only [isDihTreeEdge, Int.ofNat_eq_natCast, sub_neg_eq_add]
        exact Or.inr (by omega)
      rw [heq, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        ih ((- (Int.ofNat k)).natAbs) (by simp) (- (Int.ofNat k), b) rfl,
        dihActionHom_of_one, hf _ (by simp [isDihTreeEdge]), one_mul,
        dihActionHom_of_zero, hf _ htree, one_mul]
      ext
      · simp; omega
      · simp only [Bool.not_not]
      · rfl

private lemma dihRawGen_mem_dihedralKernel (i : Fin 2) (p : ℤ × Bool) :
    dihRawGen i p ∈ dihedralKernel := by
  rw [mem_dihedralKernel_iff_perm_zero]
  fin_cases i
  · change dihedralPermHom (dihedralQuotientHom
      ((dihTreeWord (-p.1, !p.2))⁻¹ * FreeGroup.of 0 * dihTreeWord p)) (0, false) = (0, false)
    rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, dihTreeWord_eval, dihedralQuotientHom_of_zero, dihedralPermHom_dihGen0]
    simp only [permNegBool, Equiv.coe_fn_mk]; rw [Equiv.Perm.inv_eq_iff_eq, dihTreeWord_eval]
  · change dihedralPermHom (dihedralQuotientHom
      ((dihTreeWord (1 - p.1, !p.2))⁻¹ * FreeGroup.of 1 * dihTreeWord p)) (0, false) = (0, false)
    rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, dihTreeWord_eval, dihedralQuotientHom_of_one, dihedralPermHom_dihGen1]
    simp only [permOneSubBool, Equiv.coe_fn_mk]; rw [Equiv.Perm.inv_eq_iff_eq, dihTreeWord_eval]

private def dihGenElem (p : DihGenIdx) : dihedralKernel :=
  ⟨dihRawGen p.1.1 p.1.2, dihRawGen_mem_dihedralKernel p.1.1 p.1.2⟩

private lemma dihActionHom_dihRawGen {H : Type*} [Group H] {f : Fin 2 × (ℤ × Bool) → H}
    (hf : ∀ p, isDihTreeEdge p → f p = 1) (i : Fin 2) (p : ℤ × Bool) :
    dihActionHom f (dihRawGen i p) ((0, false), 1) = ((0, false), f (i, p)) := by
  fin_cases i
  · change dihActionHom f
      ((dihTreeWord (-p.1, !p.2))⁻¹ * FreeGroup.of 0 * dihTreeWord p) ((0, false), 1) =
        ((0, false), f (0, p))
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      dihActionHom_treeWord hf p 1, dihActionHom_of_zero,
      map_inv, Equiv.Perm.inv_eq_iff_eq, mul_one, dihActionHom_treeWord hf (-p.1, !p.2) (f (0, p))]
  · change dihActionHom f
      ((dihTreeWord (1 - p.1, !p.2))⁻¹ * FreeGroup.of 1 * dihTreeWord p) ((0, false), 1) =
        ((0, false), f (1, p))
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      dihActionHom_treeWord hf p 1, dihActionHom_of_one,
      map_inv, Equiv.Perm.inv_eq_iff_eq, mul_one,
      dihActionHom_treeWord hf (1 - p.1, !p.2) (f (1, p))]

private lemma dihActionHom_ker_apply_mul {H : Type*} [Group H] (f : Fin 2 × (ℤ × Bool) → H)
    {x y : FreeGroup (Fin 2)} (_hx : x ∈ dihedralKernel) (hy : y ∈ dihedralKernel) :
    (dihActionHom f (x * y) ((0, false), 1)).2 =
      (dihActionHom f x ((0, false), 1)).2 * (dihActionHom f y ((0, false), 1)).2 := by
  have hy_pair : dihActionHom f y ((0, false), 1) =
      ((0, false), (dihActionHom f y ((0, false), 1)).2) :=
    Prod.ext (by rw [dihActionHom_fst_eq, (mem_dihedralKernel_iff_perm_zero y).mp hy]) rfl
  have hshift : ∀ (u : FreeGroup (Fin 2)) (q : ℤ × Bool) (a b : H),
      dihActionHom f u (q, a * b) =
        ((dihActionHom f u (q, a)).1, (dihActionHom f u (q, a)).2 * b) := by
    intro u
    refine FreeGroup.induction_on u (fun _ _ _ ↦ by simp) (fun i q a b ↦ ?_)
      (fun i _ q a b ↦ ?_) (fun u v ihu ihv q a b ↦ ?_)
    · fin_cases i <;> simp [dihActionHom_of_zero, dihActionHom_of_one, mul_assoc]
    · fin_cases i
      · rw [map_inv]; simp [dihActionHom, dihPermStep0, mul_assoc]
      · rw [map_inv]; simp [dihActionHom, dihPermStep1, mul_assoc]
    · rw [map_mul, Equiv.Perm.mul_apply, ihv]
      have hp : dihActionHom f v (q, a) =
          ((dihActionHom f v (q, a)).1, (dihActionHom f v (q, a)).2) := rfl
      rw [hp, ihu]; simp [Equiv.Perm.mul_apply]
  rw [map_mul, Equiv.Perm.mul_apply, hy_pair, ← one_mul (dihActionHom f y ((0, false), 1)).2,
    hshift x (0, false) 1 (dihActionHom f y ((0, false), 1)).2, one_mul]

private lemma mem_closure_range_dihGenElem (g : dihedralKernel) :
    g ∈ Subgroup.closure (Set.range dihGenElem) := by
  let K : Subgroup dihedralKernel := Subgroup.closure (Set.range dihGenElem)
  have hraw : ∀ (i : Fin 2) (p : ℤ × Bool),
      (⟨dihRawGen i p, dihRawGen_mem_dihedralKernel i p⟩ : dihedralKernel) ∈ K := fun i p ↦ by
    by_cases ht : isDihTreeEdge (i, p)
    · have h1 : (⟨dihRawGen i p, dihRawGen_mem_dihedralKernel i p⟩ : dihedralKernel) = 1 :=
        Subtype.ext (dihRawGen_eq_one_of_isDihTreeEdge ht)
      rw [h1]; exact K.one_mem
    · exact Subgroup.subset_closure ⟨⟨(i, p), ht⟩, rfl⟩
  suffices hdecomp : ∀ x : FreeGroup (Fin 2), ∃ (p : ℤ × Bool) (k : dihedralKernel),
      p = dihedralPermHom (dihedralQuotientHom x) (0, false) ∧
      k ∈ K ∧ x = dihTreeWord p * (k : FreeGroup (Fin 2)) by
    obtain ⟨p, k, hp, hkK, hx⟩ := hdecomp g.1
    rw [(mem_dihedralKernel_iff_perm_zero g.1).mp g.2] at hp; subst hp
    rw [dihTreeWord_zero_false, one_mul] at hx; exact (Subtype.ext hx : g = k) ▸ hkK
  intro x
  refine FreeGroup.induction_on x
    ⟨(0, false), 1, by simp, K.one_mem, by simp [dihTreeWord_zero_false]⟩
    (fun i ↦ ?_) (fun i _ ↦ ?_) (fun u v ⟨pu, ku, hpu, hkuK, hu_eq⟩ ⟨pv, kv, hpv, hkvK, hv_eq⟩ ↦ ?_)
  · fin_cases i
    · refine ⟨(0, true), ⟨dihRawGen 0 (0, false), dihRawGen_mem_dihedralKernel 0 (0, false)⟩,
        by change (0, true) = (dihedralPermHom (dihedralQuotientHom (FreeGroup.of 0))) (0, false)
           rw [dihedralQuotientHom_of_zero, dihedralPermHom_dihGen0]; rfl, hraw 0 (0, false), ?_⟩
      change FreeGroup.of (0 : Fin 2) = _; dsimp only [dihRawGen]
      rw [neg_zero, Bool.not_false, dihTreeWord_zero_true, dihTreeWord_zero_false]; group
    · refine ⟨(1, true), ⟨dihRawGen 1 (0, false), dihRawGen_mem_dihedralKernel 1 (0, false)⟩,
        by change (1, true) = (dihedralPermHom (dihedralQuotientHom (FreeGroup.of 1))) (0, false)
           rw [dihedralQuotientHom_of_one, dihedralPermHom_dihGen1]; rfl, hraw 1 (0, false), ?_⟩
      change FreeGroup.of (1 : Fin 2) = _; dsimp only [dihRawGen]
      rw [sub_zero, Bool.not_false, dihTreeWord_zero_false]; group
  · fin_cases i
    · refine ⟨(0, true), ⟨dihRawGen 0 (0, true), dihRawGen_mem_dihedralKernel 0 (0, true)⟩⁻¹,
        by change (0, true) = (dihedralPermHom (dihedralQuotientHom (FreeGroup.of 0)⁻¹)) (0, false)
           rw [map_inv, dihedralQuotientHom_of_zero, map_inv, dihedralPermHom_dihGen0]; rfl,
        K.inv_mem (hraw 0 (0, true)), ?_⟩
      change (FreeGroup.of (0 : Fin 2))⁻¹ = _; simp only [Subgroup.coe_inv]; dsimp only [dihRawGen]
      rw [neg_zero, Bool.not_true, dihTreeWord_zero_false]; group
    · refine ⟨(1, true), ⟨dihRawGen 1 (1, true), dihRawGen_mem_dihedralKernel 1 (1, true)⟩⁻¹,
        by change (1, true) = (dihedralPermHom (dihedralQuotientHom (FreeGroup.of 1)⁻¹)) (0, false)
           rw [map_inv, dihedralQuotientHom_of_one, map_inv, dihedralPermHom_dihGen1]; rfl,
        K.inv_mem (hraw 1 (1, true)), ?_⟩
      change (FreeGroup.of (1 : Fin 2))⁻¹ = _; simp only [Subgroup.coe_inv]; dsimp only [dihRawGen]
      rw [sub_self, Bool.not_true, dihTreeWord_zero_false]; group
  · have hstep : ∀ (w : FreeGroup (Fin 2)) (q : ℤ × Bool), ∃ (q' : ℤ × Bool) (kw : dihedralKernel),
        q' = dihedralPermHom (dihedralQuotientHom w) q ∧
        kw ∈ K ∧ w * dihTreeWord q = dihTreeWord q' * (kw : FreeGroup (Fin 2)) := by
      intro w
      refine FreeGroup.induction_on w (fun q ↦ ⟨q, 1, by simp, K.one_mem, by simp⟩)
        (fun i q ↦ ?_) (fun i _ q ↦ ?_) (fun a b iha ihb q ↦ ?_)
      · fin_cases i
        · refine ⟨(-q.1, !q.2), ⟨dihRawGen 0 q, dihRawGen_mem_dihedralKernel 0 q⟩,
            by change (-q.1, !q.2) = (dihedralPermHom (dihedralQuotientHom (FreeGroup.of 0))) q
               rw [dihedralQuotientHom_of_zero, dihedralPermHom_dihGen0]; rfl, hraw 0 q, ?_⟩
          change FreeGroup.of (0 : Fin 2) * dihTreeWord q = _; dsimp only [dihRawGen]; group
        · refine ⟨(1 - q.1, !q.2), ⟨dihRawGen 1 q, dihRawGen_mem_dihedralKernel 1 q⟩,
            by change (1 - q.1, !q.2) = (dihedralPermHom (dihedralQuotientHom (FreeGroup.of 1))) q
               rw [dihedralQuotientHom_of_one, dihedralPermHom_dihGen1]; rfl, hraw 1 q, ?_⟩
          change FreeGroup.of (1 : Fin 2) * dihTreeWord q = _; dsimp only [dihRawGen]; group
      · fin_cases i
        · refine ⟨(-q.1, !q.2),
            ⟨dihRawGen 0 (-q.1, !q.2), dihRawGen_mem_dihedralKernel 0 (-q.1, !q.2)⟩⁻¹,
            by change (-q.1, !q.2) = (dihedralPermHom (dihedralQuotientHom (FreeGroup.of 0)⁻¹)) q
               rw [map_inv, dihedralQuotientHom_of_zero, map_inv, dihedralPermHom_dihGen0]; rfl,
            K.inv_mem (hraw 0 (-q.1, !q.2)), ?_⟩
          change (FreeGroup.of (0 : Fin 2))⁻¹ * dihTreeWord q = _
          simp only [Subgroup.coe_inv]; dsimp only [dihRawGen]; rw [neg_neg, Bool.not_not]; group
        · refine ⟨(1 - q.1, !q.2),
            ⟨dihRawGen 1 (1 - q.1, !q.2), dihRawGen_mem_dihedralKernel 1 (1 - q.1, !q.2)⟩⁻¹,
            by change (1 - q.1, !q.2) = (dihedralPermHom (dihedralQuotientHom (FreeGroup.of 1)⁻¹)) q
               rw [map_inv, dihedralQuotientHom_of_one, map_inv, dihedralPermHom_dihGen1]; rfl,
            K.inv_mem (hraw 1 (1 - q.1, !q.2)), ?_⟩
          change (FreeGroup.of (1 : Fin 2))⁻¹ * dihTreeWord q = _
          simp only [Subgroup.coe_inv]; dsimp only [dihRawGen]
          have hsub : 1 - (1 - q.1) = q.1 := by ring
          rw [hsub, Bool.not_not]; group
      · obtain ⟨q₁, kb, hq₁, hkb, hb⟩ := ihb q
        obtain ⟨q₂, ka, hq₂, hka, ha⟩ := iha q₁
        refine ⟨q₂, ka * kb, by rw [map_mul, map_mul, Equiv.Perm.mul_apply, ← hq₁, ← hq₂],
          K.mul_mem hka hkb, ?_⟩
        calc (a * b) * dihTreeWord q = a * (b * dihTreeWord q) := by group
          _ = a * (dihTreeWord q₁ * (kb : FreeGroup (Fin 2))) := by rw [hb]
          _ = (dihTreeWord q₂ * (ka : FreeGroup (Fin 2))) * (kb : FreeGroup (Fin 2)) := by
            rw [← mul_assoc, ha]
          _ = dihTreeWord q₂ * ((ka * kb : dihedralKernel) : FreeGroup (Fin 2)) := by
            simp [mul_assoc]
    obtain ⟨p', kw, hp', hkwK, hstep_eq⟩ := hstep u pv
    refine ⟨p', kw * kv, by rw [map_mul, map_mul, Equiv.Perm.mul_apply, ← hpv, ← hp'],
      K.mul_mem hkwK hkvK, ?_⟩
    calc u * v = u * (dihTreeWord pv * (kv : FreeGroup (Fin 2))) := by rw [hv_eq]
      _ = (dihTreeWord p' * (kw : FreeGroup (Fin 2))) * (kv : FreeGroup (Fin 2)) := by
        rw [← mul_assoc, hstep_eq]
      _ = dihTreeWord p' * ((kw * kv : dihedralKernel) : FreeGroup (Fin 2)) := by simp [mul_assoc]

private noncomputable def dihFreeGroupBasis : FreeGroupBasis DihGenIdx dihedralKernel :=
  FreeGroupBasis.ofUniqueLift DihGenIdx dihGenElem (by
    intro H _ f
    let f' : Fin 2 × (ℤ × Bool) → H := fun p ↦ if hp : isDihTreeEdge p then 1 else f ⟨p, hp⟩
    have hf'_tree : ∀ p, isDihTreeEdge p → f' p = 1 := fun p hp ↦ by simp [f', hp]
    refine ⟨
      { toFun := fun g ↦ (dihActionHom f' g.1 ((0, false), 1)).2, map_one' := by simp,
        map_mul' := fun g₁ g₂ ↦ dihActionHom_ker_apply_mul f' g₁.2 g₂.2 },
      fun p ↦ by
        dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, dihGenElem]
        rw [dihActionHom_dihRawGen hf'_tree]; simp [f', p.2],
      fun E hE ↦ by
        ext g
        refine Subgroup.closure_induction ?_ (by simp) (fun x y _ _ hx hy ↦ ?_)
          (fun x _ hx ↦ ?_) (mem_closure_range_dihGenElem g)
        · rintro _ ⟨p, rfl⟩; rw [hE p]; dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, dihGenElem]
          rw [dihActionHom_dihRawGen hf'_tree]; simp [f', p.2]
        · rw [map_mul, hx, hy]; exact (dihActionHom_ker_apply_mul f' x.2 y.2).symm
        · rw [map_inv, hx]; dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
          have hmul :
              (dihActionHom f' ((x⁻¹ : dihedralKernel) : FreeGroup (Fin 2)) ((0, false), 1)).2 *
                (dihActionHom f' (x : FreeGroup (Fin 2)) ((0, false), 1)).2 = 1 := by
            rw [← dihActionHom_ker_apply_mul f' x⁻¹.2 x.2, ← Subgroup.coe_mul, inv_mul_cancel]
            simp
          exact (eq_inv_of_mul_eq_one_left hmul).symm ⟩)

private noncomputable def dihFreeGroupEquiv : dihedralKernel ≃* FreeGroup DihGenIdx :=
  dihFreeGroupBasis.repr

private lemma dihFreeGroupEquiv_dihRawGen (i : Fin 2) (p : ℤ × Bool) :
    dihFreeGroupEquiv ⟨dihRawGen i p, dihRawGen_mem_dihedralKernel i p⟩ =
      if hp : isDihTreeEdge (i, p) then 1 else FreeGroup.of ⟨(i, p), hp⟩ := by
  by_cases hp : isDihTreeEdge (i, p)
  · simp only [hp, ↓reduceDIte]
    have h1 : (⟨dihRawGen i p, dihRawGen_mem_dihedralKernel i p⟩ : dihedralKernel) = 1 :=
      Subtype.ext (dihRawGen_eq_one_of_isDihTreeEdge hp)
    rw [h1, map_one]
  · simp only [hp, ↓reduceDIte]
    have hsymm : dihFreeGroupBasis.repr.symm (FreeGroup.of ⟨(i, p), hp⟩) =
        ⟨dihRawGen i p, dihRawGen_mem_dihedralKernel i p⟩ := by
      simp [dihFreeGroupBasis, FreeGroupBasis.ofUniqueLift, FreeGroupBasis.ofLift, dihGenElem]
    dsimp only [dihFreeGroupEquiv]; rw [← hsymm, dihFreeGroupBasis.repr.apply_symm_apply]

/-- **Remark 3.7, part 1a**: `dihedralKernel` is a free group. -/
theorem isFreeGroup_dihedralKernel : IsFreeGroup dihedralKernel := inferInstance

/-- **Remark 3.7, part 1b**: `dihedralKernel` is not finitely generated. -/
theorem not_fg_dihedralKernel : ¬ dihedralKernel.FG := by
  classical
  rintro ⟨S, hS⟩
  have hS_grp : Subgroup.closure (S : Set dihedralKernel) = ⊤ := eq_top_iff.mpr fun x _ ↦
    (Subsemigroup.closure_le.mpr fun s hs ↦ Subgroup.subset_closure hs)
      (hS ▸ Subsemigroup.mem_top x)
  let S' : Finset (FreeGroup DihGenIdx) := S.image dihFreeGroupEquiv
  have hS'_top : Subgroup.closure (S' : Set (FreeGroup DihGenIdx)) = ⊤ := by
    have hmap := congrArg (Subgroup.map dihFreeGroupEquiv.toMonoidHom) hS_grp
    have hS'_set : (S' : Set (FreeGroup DihGenIdx)) =
        dihFreeGroupEquiv.toMonoidHom '' (S : Set dihedralKernel) := Finset.coe_image
    rw [MonoidHom.map_closure, ← hS'_set,
      Subgroup.map_top_of_surjective dihFreeGroupEquiv.toMonoidHom dihFreeGroupEquiv.surjective]
      at hmap
    exact hmap
  let used : Finset DihGenIdx := S'.biUnion (fun w ↦ (w.toWord.map Prod.fst).toFinset)
  obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset used
  let χ : FreeGroup DihGenIdx →* Multiplicative (ZMod 2) :=
    FreeGroup.lift (fun x ↦ if x = x₀ then Multiplicative.ofAdd 1 else 1)
  have hS'_ker : Subgroup.closure (S' : Set (FreeGroup DihGenIdx)) ≤ χ.ker := by
    rw [Subgroup.closure_le]; intro w hw; rw [Finset.mem_coe] at hw; change χ w = 1
    rw [← FreeGroup.mk_toWord (x := w)]
    have hletters : ∀ p ∈ w.toWord, p.1 ≠ x₀ := fun p hp heq ↦ hx₀ <|
      Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, heq⟩)⟩
    revert hletters
    induction w.toWord with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro hletters
      have hcons : FreeGroup.mk (p :: rest) = FreeGroup.mk [p] * FreeGroup.mk rest := rfl
      rw [hcons, map_mul, ih (fun q hq ↦ hletters q (List.mem_cons_of_mem p hq)), mul_one]
      have hpne : p.1 ≠ x₀ := hletters p List.mem_cons_self
      rcases p with ⟨x, _ | _⟩ <;> simp [χ, hpne]
  rw [hS'_top, top_le_iff] at hS'_ker
  have h1 : χ (FreeGroup.of x₀) = 1 := by change FreeGroup.of x₀ ∈ χ.ker; rw [hS'_ker]; trivial
  simp [χ] at h1

private lemma conjWordNorm_le_one_of_eq_conj {G : Type*} [Group G] (S : Set G)
    {a s : G} (hs : s ∈ S ∪ S⁻¹) : conjWordNorm S (a * s * a⁻¹) ≤ 1 := by
  have hprod : ([a * s * a⁻¹] : List G).prod = a * s * a⁻¹ := by simp
  rw [← hprod, conjWordNorm_def]
  refine (Group.signedWordLength_prod_le fun x hx ↦ ?_).trans (by simp)
  rw [conjClosure_union_inv, List.mem_singleton.mp hx]; exact ⟨a, s, hs, rfl⟩

private lemma conjWordNorm_le_two_of_eq_conj_mul_conj {G : Type*} [Group G] (S : Set G)
    {a b s t : G} (hs : s ∈ S ∪ S⁻¹) (ht : t ∈ S ∪ S⁻¹) :
    conjWordNorm S ((a * s * a⁻¹) * (b * t * b⁻¹)) ≤ 2 := by
  have hprod : ([a * s * a⁻¹, b * t * b⁻¹] : List G).prod = (a * s * a⁻¹) * (b * t * b⁻¹) := by simp
  rw [← hprod, conjWordNorm_def]
  refine (Group.signedWordLength_prod_le fun x hx ↦ ?_).trans (by simp)
  rw [conjClosure_union_inv]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨a, s, hs, rfl⟩
  · exact ⟨b, t, ht, rfl⟩

/-- **Remark 3.7, part 2a**: every element of $\mathbb{F}_2$ lies within
conjugation-invariant word distance at most $2$ of `dihedralKernel`. -/
theorem exists_conjWordDist_dihedralKernel_le_two (y : FreeGroup (Fin 2)) :
    ∃ g : dihedralKernel,
      (conjWordDist (stdGenSet (Fin 2)) (g : FreeGroup (Fin 2)) y : ℝ) ≤ 2 := by
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  let S := stdGenSet (Fin 2)
  have haS : a ∈ S ∪ S⁻¹ := Or.inl ⟨0, rfl⟩
  have hainvS : a⁻¹ ∈ S ∪ S⁻¹ := Or.inr (Set.mem_inv.mpr ⟨0, by simp [a]⟩)
  have hbS : b ∈ S ∪ S⁻¹ := Or.inl ⟨1, rfl⟩
  let u : FreeGroup (Fin 2) := a * b
  have hpu : dihedralQuotientHom u = dihGen0 * dihGen1 := by
    dsimp only [u, a, b]; rw [map_mul, dihedralQuotientHom_of_zero, dihedralQuotientHom_of_one]
  have hconj_t : ∀ q : ℤ,
      dihedralQuotientHom (u ^ q * a * (u ^ q)⁻¹) = (dihGen0 * dihGen1) ^ (2 * q) * dihGen0 := by
    intro q; rw [map_mul, map_mul, map_inv, map_zpow, hpu, dihedralQuotientHom_of_zero]
    calc (dihGen0 * dihGen1) ^ q * dihGen0 * ((dihGen0 * dihGen1) ^ q)⁻¹
        = (dihGen0 * dihGen1) ^ q * (dihGen0 * (dihGen0 * dihGen1) ^ (-q) * dihGen0) *
            dihGen0 := by rw [zpow_neg]; simp only [mul_assoc, dihGen0_mul_self, mul_one]
      _ = (dihGen0 * dihGen1) ^ (2 * q) * dihGen0 := by
        rw [dihGen0_conj_t_zpow, neg_neg, ← zpow_add, two_mul]
  have hlift_all : ∀ d : DihedralFreeProd, ∃ r : FreeGroup (Fin 2),
      dihedralQuotientHom r = d ∧ conjWordNorm S r ≤ 2 := by
    intro d
    rcases dihedralFreeProd_cases d with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rcases Int.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · refine ⟨(u ^ q * a * (u ^ q)⁻¹) * a⁻¹, ?_,
          by simpa using conjWordNorm_le_two_of_eq_conj_mul_conj S (a := u ^ q) (b := 1) haS hainvS⟩
        rw [map_mul, map_inv, hconj_t, dihedralQuotientHom_of_zero]
        simp only [mul_assoc, dihGen0_inv, dihGen0_mul_self, mul_one]; rw [two_mul]
      · refine ⟨(u ^ q * a * (u ^ q)⁻¹) * b, ?_,
          by simpa using conjWordNorm_le_two_of_eq_conj_mul_conj S (a := u ^ q) (b := 1) haS hbS⟩
        rw [map_mul, hconj_t, dihedralQuotientHom_of_one, mul_assoc, ← zpow_add_one]
    · rcases Int.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · refine ⟨u ^ q * a * (u ^ q)⁻¹, ?_,
          (conjWordNorm_le_one_of_eq_conj S haS).trans (by norm_num)⟩; rw [hconj_t, two_mul]
      · refine ⟨u ^ (q + 1) * b * (u ^ (q + 1))⁻¹, ?_,
          (conjWordNorm_le_one_of_eq_conj S hbS).trans (by norm_num)⟩
        rw [map_mul, map_mul, map_inv, map_zpow, hpu, dihedralQuotientHom_of_one]
        have hs1 : dihGen1 = (dihGen0 * dihGen1)⁻¹ * dihGen0 := by
          rw [mul_inv_rev, dihGen0_inv, dihGen1_inv, mul_assoc, dihGen0_mul_self, mul_one]
        calc (dihGen0 * dihGen1) ^ (q + 1) * dihGen1 * ((dihGen0 * dihGen1) ^ (q + 1))⁻¹
            = ((dihGen0 * dihGen1) ^ (q + 1) * (dihGen0 * dihGen1)⁻¹) *
                (dihGen0 * (dihGen0 * dihGen1) ^ (-(q + 1)) * dihGen0) * dihGen0 := by
              nth_rw 2 [hs1]; rw [zpow_neg]; simp only [mul_assoc, dihGen0_mul_self, mul_one]
          _ = (dihGen0 * dihGen1) ^ (2 * q + 1) * dihGen0 := by
              rw [zpow_add_one, mul_inv_cancel_right, dihGen0_conj_t_zpow (-(q + 1)), neg_neg,
                ← zpow_add]; congr 2; ring
  obtain ⟨r, hr, hnorm⟩ := hlift_all (dihedralQuotientHom y)
  have hmem : y * r⁻¹ ∈ dihedralKernel := by
    change dihedralQuotientHom (y * r⁻¹) = 1; rw [map_mul, map_inv, hr, mul_inv_cancel]
  refine ⟨⟨y * r⁻¹, hmem⟩, ?_⟩
  have hinv_eq : (y * r⁻¹) * y⁻¹ = y * r⁻¹ * y⁻¹ := by group
  rw [conjWordDist_eq_mul_inv, hinv_eq, conjWordNorm_conj, conjWordNorm_inv]
  exact_mod_cast hnorm

/-- **Remark 3.7, part 2b**: the subgroup inclusion
`Subtype.val : dihedralKernel → FreeGroup (Fin 2)` is $2$-quasi-surjective with respect to the
standard conjugation-invariant word metric on $\mathbb{F}_2$. -/
theorem isQuasiSurjective_dihedralKernel_subtype :
    @IsQuasiSurjective dihedralKernel (FreeGroup (Fin 2))
      (conjWordMetricSpace (normalClosure_stdGenSet (Fin 2))).toPseudoMetricSpace
      2 Subtype.val :=
  ⟨by norm_num, exists_conjWordDist_dihedralKernel_le_two⟩

/-- The infinite generating set $\overline{\{a^2, b^2\}} \cap G$ of `dihedralKernel` from
Remark 3.7. -/
def dihedralKernelGenSet : Set dihedralKernel :=
  {g | (g : FreeGroup (Fin 2)) ∈ conjClosure {FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 2}}

/-- Definitional unfolding of `dihedralKernelGenSet`. -/
theorem dihedralKernelGenSet_def :
    dihedralKernelGenSet =
      {g : dihedralKernel |
        (g : FreeGroup (Fin 2)) ∈ conjClosure {FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 2}} := by
  unfold dihedralKernelGenSet; rfl

private lemma dihedralKernel_eq_normalClosure :
    dihedralKernel = Subgroup.normalClosure {FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 2} := by
  let S₀ : Set (FreeGroup (Fin 2)) := {FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 2}
  let K : Subgroup (FreeGroup (Fin 2)) := Subgroup.normalClosure S₀
  have hK_norm : K.Normal := Subgroup.normalClosure_normal
  apply le_antisymm
  · let Q := FreeGroup (Fin 2) ⧸ K
    let q₀ : Q := QuotientGroup.mk (FreeGroup.of 0)
    let q₁ : Q := QuotientGroup.mk (FreeGroup.of 1)
    have hq₀ : q₀ * q₀ = 1 := by
      rw [← sq]; change QuotientGroup.mk (FreeGroup.of 0 ^ 2) = 1
      rw [QuotientGroup.eq_one_iff]; exact Subgroup.subset_normalClosure (by simp [S₀])
    have hq₁ : q₁ * q₁ = 1 := by
      rw [← sq]; change QuotientGroup.mk (FreeGroup.of 1 ^ 2) = 1
      rw [QuotientGroup.eq_one_iff]; exact Subgroup.subset_normalClosure (by simp [S₀])
    let ψ : DihedralFreeProd →* Q := CoprodI.lift fun i ↦ match i with
      | ⟨0, _⟩ => zmod2GroupHom q₀ hq₀
      | ⟨1, _⟩ => zmod2GroupHom q₁ hq₁
    have hcomp : ψ.comp dihedralQuotientHom = QuotientGroup.mk' K := by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simp [dihedralQuotientHom, ψ, zmod2GroupHom, q₀]; rfl
      · simp [dihedralQuotientHom, ψ, zmod2GroupHom, q₁]; rfl
    intro x hx; change dihedralQuotientHom x = 1 at hx
    have hker : QuotientGroup.mk' K x = 1 := by rw [← hcomp, MonoidHom.comp_apply, hx, map_one]
    exact (@QuotientGroup.eq_one_iff (FreeGroup (Fin 2)) _ K hK_norm x).mp hker
  · refine @Subgroup.normalClosure_le_normal _ _ _ dihedralKernel dihedralQuotientHom.normal_ker ?_
    rintro x (rfl | rfl)
    · change dihedralQuotientHom (FreeGroup.of 0 ^ 2) = 1
      rw [map_pow, dihedralQuotientHom_of_zero, pow_two, dihGen0_mul_self]
    · change dihedralQuotientHom (FreeGroup.of 1 ^ 2) = 1
      rw [map_pow, dihedralQuotientHom_of_one, pow_two, dihGen1_mul_self]

/-- **Remark 3.7, part 3a**: `dihedralKernelGenSet` normally generates
`dihedralKernel`. -/
theorem normalClosure_dihedralKernelGenSet : Subgroup.normalClosure dihedralKernelGenSet = ⊤ := by
  let S₀ : Set (FreeGroup (Fin 2)) := {FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 2}
  have hmain : ∀ y ∈ Subgroup.closure (conjClosure S₀), ∀ (hyK : y ∈ dihedralKernel),
      (⟨y, hyK⟩ : dihedralKernel) ∈ Subgroup.normalClosure dihedralKernelGenSet := by
    intro y hy
    refine Subgroup.closure_induction
      (fun z hz hyK ↦
        @Subgroup.subset_normalClosure dihedralKernel _ dihedralKernelGenSet ⟨z, hyK⟩ hz)
      (fun _ ↦ one_mem _) (fun z w hz _ ihz ihw hzw ↦ ?_) (fun z _ ihz hzinv ↦ ?_) hy
    · have hzK : z ∈ dihedralKernel := by
        rw [dihedralKernel_eq_normalClosure, ← subgroup_closure_conjClosure_eq_normalClosure]
        exact hz
      exact mul_mem (ihz hzK) (ihw ((dihedralKernel.mul_mem_cancel_left hzK).mp hzw))
    · exact inv_mem (ihz (inv_mem_iff.mp hzinv))
  rw [eq_top_iff]; rintro ⟨x, hx⟩ _
  refine hmain x ?_ hx
  rw [subgroup_closure_conjClosure_eq_normalClosure, ← dihedralKernel_eq_normalClosure]; exact hx

/-- **Remark 3.7, part 3b**: the inclusion
`Subtype.val : dihedralKernel → FreeGroup (Fin 2)` is not a quasi-isometric embedding when
`dihedralKernel` is equipped with the bi-invariant word metric from `dihedralKernelGenSet`. -/
theorem not_isQuasiIsometricEmbedding_dihedralKernel_subtype (L C : ℝ) :
    ¬ @Metric.IsQuasiIsometricEmbedding dihedralKernel (FreeGroup (Fin 2))
      (conjWordMetricSpace normalClosure_dihedralKernelGenSet).toPseudoMetricSpace
      (conjWordMetricSpace (normalClosure_stdGenSet (Fin 2))).toPseudoMetricSpace
      L C Subtype.val := by
  have hK_norm : ∀ n ∈ dihedralKernel, ∀ g : FreeGroup (Fin 2), g * n * g⁻¹ ∈ dihedralKernel :=
    fun _ hn g ↦ dihedralQuotientHom.normal_ker.conj_mem _ hn g
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  let g₁ : FreeGroup (Fin 2) := a ^ 2 * b ^ 2
  let g₂ : FreeGroup (Fin 2) := a * b ^ 2 * a
  have hg₁ : g₁ ∈ dihedralKernel := by
    change dihedralQuotientHom (a ^ 2 * b ^ 2) = 1
    rw [map_mul, map_pow, map_pow, dihedralQuotientHom_of_zero, dihedralQuotientHom_of_one,
      pow_two, pow_two, dihGen0_mul_self, dihGen1_mul_self, mul_one]
  have hg₂ : g₂ ∈ dihedralKernel := by
    change dihedralQuotientHom (a * b ^ 2 * a) = 1
    rw [map_mul, map_mul, map_pow, dihedralQuotientHom_of_zero, dihedralQuotientHom_of_one,
      pow_two, dihGen1_mul_self, mul_one, dihGen0_mul_self]
  let h₁ : dihedralKernel := ⟨g₁, hg₁⟩
  let h₂ : dihedralKernel := ⟨g₂, hg₂⟩
  have hconj_F2 : IsConj (Subtype.val h₁) (Subtype.val h₂) := by
    refine (isConj_iff_exists_mul_inv' g₁ g₂).mpr ⟨a⁻¹, ?_⟩
    dsimp only [g₁, g₂, a, b]; rw [inv_inv, pow_two, pow_two]; group
  let p₀ : DihGenIdx := ⟨(0, (0, true)), by simp [isDihTreeEdge]⟩
  let q₁ : DihGenIdx := ⟨(1, (1, true)), by simp [isDihTreeEdge]⟩
  let q₂ : DihGenIdx := ⟨(1, (1, false)), by simp [isDihTreeEdge]⟩
  have hp₀_raw : dihRawGen 0 (0, true) = a ^ 2 := by
    dsimp only [dihRawGen, a]
    rw [neg_zero, Bool.not_true, dihTreeWord_zero_false, dihTreeWord_zero_true, pow_two]; group
  have hq₁_raw : dihRawGen 1 (1, true) = b ^ 2 := by
    dsimp only [dihRawGen, b]; rw [sub_self, Bool.not_true, dihTreeWord_zero_false]
    have h1t : dihTreeWord (1, true) = FreeGroup.of 1 * 1 := by
      change dihTreeWord (Int.ofNat (0 + 1), true) = _
      rw [dihTreeWord_ofNat_succ]; simp [dihTreeWord_zero_false]
    rw [h1t, pow_two]; group
  have hq₂_raw : dihRawGen 1 (1, false) = a⁻¹ * b ^ 2 * a := by
    dsimp only [dihRawGen, a, b]; rw [sub_self, Bool.not_false, dihTreeWord_zero_true]
    have h1f : dihTreeWord (1, false) = FreeGroup.of 1 * FreeGroup.of 0 := by
      change dihTreeWord (Int.ofNat (0 + 1), false) = _
      rw [dihTreeWord_ofNat_succ]; simp [dihTreeWord_zero_true]
    rw [h1f, pow_two]; group
  have hh₁_eq : h₁ = ⟨dihRawGen 0 (0, true), dihRawGen_mem_dihedralKernel 0 (0, true)⟩ *
      ⟨dihRawGen 1 (1, true), dihRawGen_mem_dihedralKernel 1 (1, true)⟩ := by
    ext; simp [h₁, g₁, hp₀_raw, hq₁_raw]
  have hh₂_eq : h₂ = ⟨dihRawGen 0 (0, true), dihRawGen_mem_dihedralKernel 0 (0, true)⟩ *
      ⟨dihRawGen 1 (1, false), dihRawGen_mem_dihedralKernel 1 (1, false)⟩ := by
    ext; simp only [h₂, g₂, Subgroup.coe_mul, hp₀_raw, hq₂_raw, pow_two]; group
  have he_h₁ : dihFreeGroupEquiv h₁ = FreeGroup.of p₀ * FreeGroup.of q₁ := by
    rw [hh₁_eq, map_mul, dihFreeGroupEquiv_dihRawGen, dihFreeGroupEquiv_dihRawGen]
    simp [p₀, q₁, isDihTreeEdge]
  have he_h₂ : dihFreeGroupEquiv h₂ = FreeGroup.of p₀ * FreeGroup.of q₂ := by
    rw [hh₂_eq, map_mul, dihFreeGroupEquiv_dihRawGen, dihFreeGroupEquiv_dihRawGen]
    simp [p₀, q₂, isDihTreeEdge]
  classical
  let φ : FreeGroup DihGenIdx →* Multiplicative ℤ :=
    FreeGroup.lift (fun x ↦ Multiplicative.ofAdd (if x = q₁ then (1 : ℤ) else 0))
  let ψ₀ : FreeGroup DihGenIdx → ℝ := fun z ↦ ((Multiplicative.toAdd (φ z) : ℤ) : ℝ)
  have hψ₀_add : ∀ x y : FreeGroup DihGenIdx, ψ₀ (x * y) = ψ₀ x + ψ₀ y := fun x y ↦ by
    dsimp only [ψ₀]; rw [map_mul, toAdd_mul, Int.cast_add]
  have hψ₀ : Group.IsHomogeneousQuasimorphism ψ₀ := by
    refine ⟨⟨0, Group.isQuasimorphismWith_iff.mpr ⟨le_rfl, fun x y ↦ ?_⟩⟩, fun x n ↦ ?_⟩
    · simp [hψ₀_add]
    · simp [ψ₀, map_zpow, toAdd_zpow]
  have hq₁_ne_p₀ : q₁ ≠ p₀ := fun h ↦ by
    have h' := congrArg (fun x : DihGenIdx ↦ x.1.1) h; simp [q₁, p₀] at h'
  have hq₁_ne_q₂ : q₁ ≠ q₂ := fun h ↦ by
    have h' := congrArg (fun x : DihGenIdx ↦ x.1.2.2) h; simp [q₁, q₂] at h'
  have hψ₀_h₁ : ψ₀ (dihFreeGroupEquiv h₁) = 1 := by
    rw [he_h₁, hψ₀_add]; simp [ψ₀, φ, hq₁_ne_p₀.symm]
  have hψ₀_h₂ : ψ₀ (dihFreeGroupEquiv h₂) = 0 := by
    rw [he_h₂, hψ₀_add]; simp [ψ₀, φ, hq₁_ne_p₀.symm, hq₁_ne_q₂.symm]
  let ψ : dihedralKernel → ℝ := ψ₀ ∘ dihFreeGroupEquiv
  have hψ : Group.IsHomogeneousQuasimorphism ψ := hψ₀.comp_monoidHom dihFreeGroupEquiv.toMonoidHom
  have hsep : ψ h₁ ≠ ψ h₂ := by simp only [ψ, Function.comp_apply, hψ₀_h₁, hψ₀_h₂]; norm_num
  have hψ_raw : ∀ (i : Fin 2) (p : ℤ × Bool),
      |ψ ⟨dihRawGen i p, dihRawGen_mem_dihedralKernel i p⟩| ≤ 1 := by
    intro i p; dsimp only [ψ, Function.comp_apply]; rw [dihFreeGroupEquiv_dihRawGen]
    split_ifs with hp
    · simp [ψ₀]
    · simp only [ψ₀, φ, FreeGroup.lift_apply_of, toAdd_ofAdd]
      split_ifs <;> norm_num
  have hB : ∀ s ∈ dihedralKernelGenSet, |ψ s| ≤ 2 + Group.quasimorphismDefect ψ := by
    rintro ⟨s, hsK⟩ hs; simp only [dihedralKernelGenSet, Set.mem_ofPred_eq] at hs
    obtain ⟨u, t, ht, rfl⟩ := hs
    let q : ℤ × Bool := dihedralPermHom (dihedralQuotientHom u⁻¹) (0, false)
    have hq_eq : (dihedralPermHom (dihedralQuotientHom u⁻¹)) (0, false) =
        (dihedralPermHom (dihedralQuotientHom (dihTreeWord q))) (0, false) :=
      (dihTreeWord_eval q).symm
    have hgu : u * dihTreeWord q ∈ dihedralKernel := by
      rw [mem_dihedralKernel_iff_perm_zero, map_mul, map_mul, Equiv.Perm.mul_apply, ← hq_eq,
        map_inv, map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    let gu : dihedralKernel := ⟨u * dihTreeWord q, hgu⟩
    have hK_norm_inv : ∀ n ∈ dihedralKernel, ∀ g : FreeGroup (Fin 2),
        g⁻¹ * n * g ∈ dihedralKernel := fun n hn g ↦ by
      have h1 := hK_norm n hn g⁻¹; rwa [inv_inv] at h1
    have hconj_s : (⟨u * t * u⁻¹, hsK⟩ : dihedralKernel) =
        gu * ⟨(dihTreeWord q)⁻¹ * t * dihTreeWord q, by
          have heq_t : (dihTreeWord q)⁻¹ * t * dihTreeWord q =
              (u * dihTreeWord q)⁻¹ * (u * t * u⁻¹) * ((u * dihTreeWord q)⁻¹)⁻¹ := by group
          rw [heq_t]; exact hK_norm _ hsK _⟩ * gu⁻¹ := by
      ext; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; dsimp only [gu]; group
    rw [hconj_s, hψ.map_conj]
    have hprod_bound : ∀ (e₁ e₂ : dihedralKernel),
        |ψ e₁| ≤ 1 → |ψ e₂| ≤ 1 → |ψ (e₁ * e₂)| ≤ 2 + Group.quasimorphismDefect ψ := by
      intro e₁ e₂ he₁ he₂; have hdef := hψ.1.abs_map_mul_sub_le e₁ e₂
      have htri : |ψ (e₁ * e₂)| ≤ |ψ (e₁ * e₂) - ψ e₁ - ψ e₂| + |ψ e₁| + |ψ e₂| := by
        calc |ψ (e₁ * e₂)| = |ψ (e₁ * e₂) - ψ e₁ - ψ e₂ + ψ e₁ + ψ e₂| := by congr 1; ring
          _ ≤ |ψ (e₁ * e₂) - ψ e₁ - ψ e₂ + ψ e₁| + |ψ e₂| := abs_add_le _ _
          _ ≤ |ψ (e₁ * e₂) - ψ e₁ - ψ e₂| + |ψ e₁| + |ψ e₂| := by
            linarith [abs_add_le (ψ (e₁ * e₂) - ψ e₁ - ψ e₂) (ψ e₁)]
      linarith
    have ht_mem : t ∈ dihedralKernel := by
      rw [dihedralKernel_eq_normalClosure]
      rcases ht with ht | ht
      · exact Subgroup.subset_normalClosure ht
      · exact inv_mem_iff.mp (Subgroup.subset_normalClosure ht)
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inv] at ht
    rcases ht with (rfl | rfl) | (ht1 | ht2)
    · have heq : (⟨(dihTreeWord q)⁻¹ * FreeGroup.of 0 ^ 2 * dihTreeWord q,
          hK_norm_inv _ ht_mem _⟩ : dihedralKernel) =
          ⟨dihRawGen 0 (-q.1, !q.2), dihRawGen_mem_dihedralKernel 0 (-q.1, !q.2)⟩ *
          ⟨dihRawGen 0 q, dihRawGen_mem_dihedralKernel 0 q⟩ := by
        ext; simp only [Subgroup.coe_mul]; dsimp only [dihRawGen]
        rw [neg_neg, Bool.not_not, Prod.mk.eta, pow_two]; group
      rw [heq]; exact hprod_bound _ _ (hψ_raw 0 (-q.1, !q.2)) (hψ_raw 0 q)
    · have heq : (⟨(dihTreeWord q)⁻¹ * FreeGroup.of 1 ^ 2 * dihTreeWord q,
          hK_norm_inv _ ht_mem _⟩ : dihedralKernel) =
          ⟨dihRawGen 1 (1 - q.1, !q.2), dihRawGen_mem_dihedralKernel 1 (1 - q.1, !q.2)⟩ *
          ⟨dihRawGen 1 q, dihRawGen_mem_dihedralKernel 1 q⟩ := by
        ext; simp only [Subgroup.coe_mul]; dsimp only [dihRawGen]
        have hsub : 1 - (1 - q.1) = q.1 := by ring
        rw [hsub, Bool.not_not, Prod.mk.eta, pow_two]; group
      rw [heq]; exact hprod_bound _ _ (hψ_raw 1 (1 - q.1, !q.2)) (hψ_raw 1 q)
    · have ht1' : t = (FreeGroup.of 0 ^ 2)⁻¹ := inv_eq_iff_eq_inv.mp ht1; subst ht1'
      have heq : (⟨(dihTreeWord q)⁻¹ * (FreeGroup.of 0 ^ 2)⁻¹ * dihTreeWord q,
          hK_norm_inv _ ht_mem _⟩ : dihedralKernel) =
          ⟨dihRawGen 0 q, dihRawGen_mem_dihedralKernel 0 q⟩⁻¹ *
          ⟨dihRawGen 0 (-q.1, !q.2), dihRawGen_mem_dihedralKernel 0 (-q.1, !q.2)⟩⁻¹ := by
        ext; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; dsimp only [dihRawGen]
        rw [neg_neg, Bool.not_not, Prod.mk.eta, pow_two]; group
      rw [heq]; exact hprod_bound _ _
        (by rw [hψ.2.map_inv, abs_neg]; exact hψ_raw 0 q)
        (by rw [hψ.2.map_inv, abs_neg]; exact hψ_raw 0 (-q.1, !q.2))
    · have ht2' : t = (FreeGroup.of 1 ^ 2)⁻¹ := inv_eq_iff_eq_inv.mp ht2; subst ht2'
      have heq : (⟨(dihTreeWord q)⁻¹ * (FreeGroup.of 1 ^ 2)⁻¹ * dihTreeWord q,
          hK_norm_inv _ ht_mem _⟩ : dihedralKernel) =
          ⟨dihRawGen 1 q, dihRawGen_mem_dihedralKernel 1 q⟩⁻¹ *
          ⟨dihRawGen 1 (1 - q.1, !q.2), dihRawGen_mem_dihedralKernel 1 (1 - q.1, !q.2)⟩⁻¹ := by
        ext; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; dsimp only [dihRawGen]
        have hsub : 1 - (1 - q.1) = q.1 := by ring
        rw [hsub, Bool.not_not, Prod.mk.eta, pow_two]; group
      rw [heq]; exact hprod_bound _ _
        (by rw [hψ.2.map_inv, abs_neg]; exact hψ_raw 1 q)
        (by rw [hψ.2.map_inv, abs_neg]; exact hψ_raw 1 (1 - q.1, !q.2))
  have hB0 : 0 ≤ 2 + Group.quasimorphismDefect ψ := by
    have := Group.quasimorphismDefect_nonneg ψ; linarith
  let _ : PseudoMetricSpace dihedralKernel :=
    (conjWordMetricSpace normalClosure_dihedralKernelGenSet).toPseudoMetricSpace
  let _ : PseudoMetricSpace (FreeGroup (Fin 2)) :=
    (conjWordMetricSpace (normalClosure_stdGenSet (Fin 2))).toPseudoMetricSpace
  exact not_isQuasiIsometricEmbedding_of_conj_of_hom
    (isBiInvariantDist_conjWordMetricSpace normalClosure_dihedralKernelGenSet)
    (isBiInvariantDist_conjWordMetricSpace (normalClosure_stdGenSet (Fin 2)))
    dihedralKernel.subtype
    (lipschitzWith_of_isHomogeneousQuasimorphism normalClosure_dihedralKernelGenSet hψ hB0 hB)
    (isPosHomogeneous_of_isPowerHomogeneous hψ.2) hsep hconj_F2 L C

end Remark37

end Papers.arxiv_2407_18027

end
