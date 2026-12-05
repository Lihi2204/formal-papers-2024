module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Csaba, Judit Nagy-György, "On the
   Advice Complexity of Online Matching on the Line", arXiv:2408.11161,
   https://arxiv.org/abs/2408.11161, DOI: https://doi.org/10.46298/dmtcs.14125. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2408_11161.LowerBound
public import Papers.arxiv_2408_11161.Rescale

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Online Baseline, Non-Vacuity Witnesses, and Edge-Case Witnesses

Provides:
1. A concrete `(2n - 1)`-competitive deterministic advice-free online matching algorithm
   `permutationAlg : OnlineAlg` (the Khuller–Mitchell–Vazirani / Kalyanasundaram–Pruhs
   permutation algorithm cited in `main.tex:45`), proved unconditionally under standard Lean axioms.
2. Unconditional non-degenerate joint non-vacuity witnesses inhabiting all main hypotheses of
   Theorems 3–5, Corollary 6, and Theorem 7 on concrete `n = 4, k = 2` instances.
3. Compiling standard-Lean-axioms witnesses for the Section 3 edge-case refinements documented in
   `README.md` (`## Formalization Notes`):
   - `divide_boundary_split_suboptimal` (`main.tex:196-227`),
   - `lr_static_bit_suboptimal_on_coincident` (`main.tex:223-226, 250`),
   - `rescale_N_minus_two_invalid` (`main.tex:258`).

## Main definitions

- `Papers.arxiv_2408_11161.permutationAlg`: deterministic `(2n - 1)`-competitive online
  matching algorithm (`OnlineAlg`).

## Main results

- `Papers.arxiv_2408_11161.permutationAlg_valid`: validity of `permutationAlg`.
- `Papers.arxiv_2408_11161.permutationAlg_isCompetitive`: `(2n - 1, 0)`-competitiveness of
  `permutationAlg`.
- `Papers.arxiv_2408_11161.witness_section3_joint`: non-degenerate joint non-vacuity witness
  instantiating Theorems 5 and 7 and Corollary 6 with `permutationAlg` on `n = 4, k = 2`.
- `Papers.arxiv_2408_11161.divide_boundary_split_suboptimal`,
  `Papers.arxiv_2408_11161.lr_static_bit_suboptimal_on_coincident`,
  `Papers.arxiv_2408_11161.rescale_N_minus_two_invalid`: edge-case witnesses for Section 3.
-/

public section

namespace Papers.arxiv_2408_11161

/-! ### Part 1: Concrete `(2n - 1)`-competitive KMV Permutation Algorithm -/

/-- Cost of a partial injection matching `m` requests to `m` distinct servers among `n`. -/
private def partialCost {n m : ℕ} (s : Fin n → ℝ) (r : Fin m → ℝ) (f : Fin m → Fin n) : ℝ :=
  ∑ u : Fin m, |r u - s (f u)|

/-- Predicate asserting that `f : Fin m → Fin n` is a minimum-cost injective partial matching. -/
private def IsPartialOpt {n m : ℕ} (s : Fin n → ℝ) (r : Fin m → ℝ) (f : Fin m → Fin n) : Prop :=
  Function.Injective f ∧
    ∀ g : Fin m → Fin n, Function.Injective g → partialCost s r f ≤ partialCost s r g

/-- Every prefix of length `m ≤ n` admits a minimum-cost injective partial matching. -/
private theorem exists_partialOpt {n m : ℕ} (hm : m ≤ n) (s : Fin n → ℝ) (r : Fin m → ℝ) :
    ∃ f : Fin m → Fin n, IsPartialOpt s r f := by
  classical
  let S : Finset (Fin m → Fin n) := Finset.univ.filter Function.Injective
  have hne : S.Nonempty := by
    refine ⟨fun u ↦ ⟨u.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro a b hab
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
  obtain ⟨f, hfS, hfmin⟩ := Finset.exists_min_image S (partialCost s r) hne
  refine ⟨f, (Finset.mem_filter.mp hfS).2, fun g hg ↦ ?_⟩
  exact hfmin g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)

/-- Alternating path termination in the bipartite graph of two injective partial matchings
`f : Fin m → Fin n` and `g : Fin (m + 1) → Fin n`, starting from `u₀ : Fin m` whose server
`f u₀` is not hit by `g ∘ Fin.castSucc`. -/
private theorem altWalk_terminate {n m : ℕ} {f : Fin m → Fin n} {g : Fin (m + 1) → Fin n}
    (hg : Function.Injective g) (u₀ : Fin m)
    (hstart : ∀ v : Fin m, g v.castSucc ≠ f u₀) :
    ∃ (L : ℕ) (_ : 1 ≤ L) (_ : L ≤ m) (seq : Fin L → Fin m),
      seq ⟨0, by omega⟩ = u₀ ∧
      Function.Injective seq ∧
      (∀ k : ℕ, (hk : k + 1 < L) →
        f (seq ⟨k + 1, hk⟩) = g (seq ⟨k, by omega⟩).castSucc) ∧
      (∀ u : Fin m, f u ≠ g (seq ⟨L - 1, by omega⟩).castSucc) := by
  classical
  let nextReq : Fin m → Option (Fin m) := fun u ↦
    if h : ∃ u' : Fin m, f u' = g u.castSucc then some h.choose else none
  let walk : ℕ → Option (Fin m) := Nat.rec (some u₀) (fun _ o ↦ o.bind nextReq)
  have hwalk0 : walk 0 = some u₀ := rfl
  have hwalk_succ : ∀ k, walk (k + 1) = (walk k).bind nextReq := fun _ ↦ rfl
  have hstep_some : ∀ {k : ℕ} {v : Fin m}, walk (k + 1) = some v →
      ∃ u : Fin m, walk k = some u ∧ f v = g u.castSucc := by
    intro k v hkv
    rw [hwalk_succ] at hkv
    cases hwk : walk k with
    | none => simp [hwk] at hkv
    | some u =>
      rw [hwk, Option.bind_some] at hkv
      dsimp only [nextReq] at hkv
      split_ifs at hkv with hex
      have hv_eq : hex.choose = v := Option.some.inj hkv
      exact ⟨u, rfl, hv_eq ▸ hex.choose_spec⟩
  have hwalk_inj : ∀ a b : ℕ, ∀ u : Fin m,
      walk a = some u → walk b = some u → a = b := by
    intro a
    induction a with
    | zero =>
      intro b u ha hb
      have hu : u = u₀ := Option.some.inj (ha.symm.trans hwalk0)
      subst hu
      cases b with
      | zero => rfl
      | succ b' =>
        obtain ⟨v, _, hfv⟩ := hstep_some hb
        exact False.elim (hstart v hfv.symm)
    | succ a' ih =>
      intro b u ha hb
      cases b with
      | zero =>
        have hu : u = u₀ := Option.some.inj (hb.symm.trans hwalk0)
        subst hu
        obtain ⟨v, _, hfv⟩ := hstep_some ha
        exact False.elim (hstart v hfv.symm)
      | succ b' =>
        obtain ⟨v₁, hv₁, hfv₁⟩ := hstep_some ha
        obtain ⟨v₂, hv₂, hfv₂⟩ := hstep_some hb
        have hv_eq : v₁ = v₂ := Fin.castSucc_injective m (hg (hfv₁.symm.trans hfv₂))
        subst hv_eq
        exact congrArg Nat.succ (ih b' v₁ hv₁ hv₂)
  let Snone : Finset ℕ := (Finset.range (m + 1)).filter (fun k ↦ (walk k).isNone)
  have hSnone_ne : Snone.Nonempty := by
    refine Classical.byContradiction fun hne ↦ ?_
    have hall : ∀ k ≤ m, walk k ≠ none := by
      intro k hk hwk
      exact hne ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), Option.isNone_iff_eq_none.mpr hwk⟩⟩
    let φ : Fin (m + 1) → Fin m := fun k ↦
      (walk k.1).get (Option.isSome_iff_ne_none.mpr (hall k.1 (by omega)))
    have hφ_some : ∀ k : Fin (m + 1), walk k.1 = some (φ k) := fun k ↦
      (Option.some_get _).symm
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have h1 := hφ_some a
      have h2 := hφ_some b
      rw [hab] at h1
      exact Fin.ext (hwalk_inj a.1 b.1 (φ b) h1 h2)
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_fin] at hcard
    omega
  let L : ℕ := Snone.min' hSnone_ne
  have hL_mem : L ∈ Snone := Finset.min'_mem Snone hSnone_ne
  have hL_none : walk L = none :=
    Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp hL_mem).2
  have hLm : L ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hL_mem).1)
  have hL_min : ∀ k < L, walk k ≠ none := by
    intro k hk hwk
    have hk_mem : k ∈ Snone := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Option.isNone_iff_eq_none.mpr hwk⟩
    have hle : L ≤ k := Finset.min'_le Snone k hk_mem
    omega
  have hL1 : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    rw [hL0, hwalk0] at hL_none
    exact nomatch hL_none
  let seq : Fin L → Fin m := fun k ↦
    (walk k.1).get (Option.isSome_iff_ne_none.mpr (hL_min k.1 k.2))
  have hseq_some : ∀ k : Fin L, walk k.1 = some (seq k) := fun k ↦ (Option.some_get _).symm
  refine ⟨L, hL1, hLm, seq, ?_, ?_, ?_, ?_⟩
  · have h := hseq_some ⟨0, by omega⟩
    exact Option.some.inj (h.symm.trans hwalk0)
  · intro a b hab
    have h1 := hseq_some a
    have h2 := hseq_some b
    rw [hab] at h1
    exact Fin.ext (hwalk_inj a.1 b.1 (seq b) h1 h2)
  · intro k hk
    obtain ⟨u, hu, heq⟩ := hstep_some (hseq_some ⟨k + 1, hk⟩)
    have hu_eq : u = seq ⟨k, by omega⟩ :=
      Option.some.inj (hu.symm.trans (hseq_some ⟨k, by omega⟩))
    rw [heq, hu_eq]
  · intro u hu
    have hlast : walk (L - 1 + 1) = none := by
      have : L - 1 + 1 = L := by omega
      rw [this]
      exact hL_none
    rw [hwalk_succ, hseq_some ⟨L - 1, by omega⟩, Option.bind_some] at hlast
    dsimp only [nextReq] at hlast
    rw [dite_eq_left (⟨u, hu⟩ : ∃ u' : Fin m, f u' = g (seq ⟨L - 1, by omega⟩).castSucc)] at hlast
    exact nomatch hlast

/-- Matroid-style extension property of minimum-cost partial matchings (Khuller–Mitchell–Vazirani
1994): any minimum-cost `m`-matching `f` extends to a minimum-cost `(m + 1)`-matching `g` using a
superset of servers (`image f ⊆ image g`). -/
private theorem exists_partialOpt_extend {n m : ℕ} (hm : m + 1 ≤ n)
    (s : Fin n → ℝ) (r : Fin (m + 1) → ℝ)
    {f : Fin m → Fin n} (hf : IsPartialOpt s (fun u ↦ r u.castSucc) f) :
    ∃ g : Fin (m + 1) → Fin n,
      IsPartialOpt s r g ∧ Finset.univ.image f ⊆ Finset.univ.image g := by
  classical
  let Opts : Finset (Fin (m + 1) → Fin n) := Finset.univ.filter (IsPartialOpt s r)
  have hne : Opts.Nonempty := by
    obtain ⟨g, hg⟩ := exists_partialOpt hm s r
    exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
  let deficit : (Fin (m + 1) → Fin n) → ℕ := fun g ↦
    ((Finset.univ.image f) \ (Finset.univ.image g)).card
  obtain ⟨g, hgO, hgmin⟩ := Finset.exists_min_image Opts deficit hne
  have hg : IsPartialOpt s r g := (Finset.mem_filter.mp hgO).2
  by_cases hsub : Finset.univ.image f ⊆ Finset.univ.image g
  · exact ⟨g, hg, hsub⟩
  · exfalso
    obtain ⟨j₀, hj₀f, hj₀_not_g⟩ := Finset.not_subset.mp hsub
    obtain ⟨u₀, _, hu₀⟩ := Finset.mem_image.mp hj₀f
    have hstart : ∀ v : Fin m, g v.castSucc ≠ f u₀ := fun v hv ↦
      hj₀_not_g (hu₀ ▸ hv ▸ Finset.mem_image_of_mem g (Finset.mem_univ _))
    obtain ⟨L, hL1, hLm, seq, hseq0, hseq_inj, hseq_step, hseq_end⟩ :=
      altWalk_terminate hg.1 u₀ hstart
    let V : Finset (Fin m) := Finset.univ.image seq
    let f₁ : Fin m → Fin n := fun u ↦ if u ∈ V then g u.castSucc else f u
    let g₁ : Fin (m + 1) → Fin n := fun w ↦
      if hw : w.1 < m then
        if (⟨w.1, hw⟩ : Fin m) ∈ V then f ⟨w.1, hw⟩ else g w
      else g w
    have hV_closed_g : ∀ u ∈ V, ∀ v : Fin m, g u.castSucc = f v → v ∈ V := by
      intro u huV v hgv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp huV
      have hk_lt : k.1 < L := k.2
      by_cases hkl : k.1 + 1 < L
      · have hfv : f v = f (seq ⟨k.1 + 1, hkl⟩) := hgv.symm.trans (hseq_step k.1 hkl).symm
        rw [hf.1 hfv]
        exact Finset.mem_image_of_mem seq (Finset.mem_univ _)
      · have hk_last : k = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hk_last] at hgv
        exact False.elim (hseq_end v hgv.symm)
    have hf₁_inj : Function.Injective f₁ := by
      intro a b hab
      dsimp only [f₁] at hab
      split_ifs at hab with ha hb hb
      · exact Fin.castSucc_injective m (hg.1 hab)
      · exact False.elim (hb (hV_closed_g a ha b hab))
      · exact False.elim (ha (hV_closed_g b hb a hab.symm))
      · exact hf.1 hab
    have hV_closed_f : ∀ u ∈ V, ∀ w : Fin (m + 1), f u = g w →
        ∃ (hw : w.1 < m), (⟨w.1, hw⟩ : Fin m) ∈ V := by
      intro u huV w hfw
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp huV
      have hk_lt : k.1 < L := k.2
      by_cases hk0 : k.1 = 0
      · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk_eq, hseq0, hu₀] at hfw
        exact False.elim (hj₀_not_g (hfw ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)))
      · have hprev : f (seq k) = g (seq ⟨k.1 - 1, by omega⟩).castSucc := by
          have := hseq_step (k.1 - 1) (by omega)
          have hidx : (⟨k.1 - 1 + 1, by omega⟩ : Fin L) = k := Fin.ext (by dsimp only; omega)
          rwa [hidx] at this
        have hw_eq : w = (seq ⟨k.1 - 1, by omega⟩).castSucc := hg.1 (hfw.symm.trans hprev)
        have hw_lt : w.1 < m := by rw [hw_eq]; exact (seq ⟨k.1 - 1, by omega⟩).2
        refine ⟨hw_lt, ?_⟩
        have hfin : (⟨w.1, hw_lt⟩ : Fin m) = seq ⟨k.1 - 1, by omega⟩ :=
          Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) hw_eq)
        rw [hfin]
        exact Finset.mem_image_of_mem seq (Finset.mem_univ _)
    have hg₁_inj : Function.Injective g₁ := by
      intro a b hab
      dsimp only [g₁] at hab
      by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
      · rw [dite_eq_left ha, dite_eq_left hb] at hab
        by_cases hVa : (⟨a.1, ha⟩ : Fin m) ∈ V <;> by_cases hVb : (⟨b.1, hb⟩ : Fin m) ∈ V
        · rw [ite_eq_left hVa, ite_eq_left hVb] at hab
          exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (hf.1 hab))
        · rw [ite_eq_left hVa, ite_eq_right hVb] at hab
          obtain ⟨_, hV⟩ := hV_closed_f ⟨a.1, ha⟩ hVa b hab
          exact False.elim (hVb hV)
        · rw [ite_eq_right hVa, ite_eq_left hVb] at hab
          obtain ⟨_, hV⟩ := hV_closed_f ⟨b.1, hb⟩ hVb a hab.symm
          exact False.elim (hVa hV)
        · rw [ite_eq_right hVa, ite_eq_right hVb] at hab
          exact hg.1 hab
      · rw [dite_eq_left ha, dite_eq_right hb] at hab
        by_cases hVa : (⟨a.1, ha⟩ : Fin m) ∈ V
        · rw [ite_eq_left hVa] at hab
          obtain ⟨hb', _⟩ := hV_closed_f ⟨a.1, ha⟩ hVa b hab
          exact False.elim (hb hb')
        · rw [ite_eq_right hVa] at hab
          exact hg.1 hab
      · rw [dite_eq_right ha, dite_eq_left hb] at hab
        by_cases hVb : (⟨b.1, hb⟩ : Fin m) ∈ V
        · rw [ite_eq_left hVb] at hab
          obtain ⟨ha', _⟩ := hV_closed_f ⟨b.1, hb⟩ hVb a hab.symm
          exact False.elim (ha ha')
        · rw [ite_eq_right hVb] at hab
          exact hg.1 hab
      · rw [dite_eq_right ha, dite_eq_right hb] at hab
        exact hg.1 hab
    have hcost_sum :
        partialCost s (fun u ↦ r u.castSucc) f₁ + partialCost s r g₁ =
        partialCost s (fun u ↦ r u.castSucc) f + partialCost s r g := by
      unfold partialCost
      rw [Fin.sum_univ_castSucc (f := fun w ↦ |r w - s (g₁ w)|),
        Fin.sum_univ_castSucc (f := fun w ↦ |r w - s (g w)|)]
      have hlast_eq : g₁ (Fin.last m) = g (Fin.last m) := by
        dsimp only [g₁]
        rw [dite_eq_right (by simp)]
      rw [hlast_eq, ← add_assoc, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hg₁_u : g₁ u.castSucc = if u ∈ V then f u else g u.castSucc := by
        dsimp only [g₁]
        simp only [Fin.val_castSucc]
        rw [dite_eq_left u.2]
      rw [hg₁_u]
      dsimp only [f₁]
      split_ifs <;> ring
    have hg₁_opt : IsPartialOpt s r g₁ := by
      refine ⟨hg₁_inj, fun h hh ↦ ?_⟩
      have hf_le : partialCost s (fun u ↦ r u.castSucc) f ≤
          partialCost s (fun u ↦ r u.castSucc) f₁ := hf.2 f₁ hf₁_inj
      have hg_le : partialCost s r g ≤ partialCost s r h := hg.2 h hh
      linarith
    have hssub : (Finset.univ.image f) \ (Finset.univ.image g₁) ⊂
        (Finset.univ.image f) \ (Finset.univ.image g) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro j hj
        obtain ⟨hjf, hj_not_g₁⟩ := Finset.mem_sdiff.mp hj
        refine Finset.mem_sdiff.mpr ⟨hjf, fun hjg ↦ hj_not_g₁ ?_⟩
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hjg
        by_cases hw : w.1 < m
        · by_cases hVw : (⟨w.1, hw⟩ : Fin m) ∈ V
          · obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp hVw
            have hk_lt : k.1 < L := k.2
            have hw_cast : w = (seq k).castSucc := by
              apply Fin.ext
              simpa [Fin.val_castSucc] using (congrArg (Fin.val : Fin m → ℕ) hk_eq).symm
            by_cases hkl : k.1 + 1 < L
            · have hnext : g w = f (seq ⟨k.1 + 1, hkl⟩) := by
                rw [hw_cast]
                exact (hseq_step k.1 hkl).symm
              rw [hnext]
              refine Finset.mem_image.mpr ⟨(seq ⟨k.1 + 1, hkl⟩).castSucc, Finset.mem_univ _, ?_⟩
              dsimp only [g₁]
              simp only [Fin.val_castSucc]
              rw [dite_eq_left (seq ⟨k.1 + 1, hkl⟩).2,
                ite_eq_left (Finset.mem_image_of_mem seq (Finset.mem_univ _))]
            · have hk_last : k = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hw_cast, hk_last] at hjf
              obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hjf
              exact False.elim (hseq_end u hu)
          · refine Finset.mem_image.mpr ⟨w, Finset.mem_univ _, ?_⟩
            dsimp only [g₁]
            rw [dite_eq_left hw, ite_eq_right hVw]
        · refine Finset.mem_image.mpr ⟨w, Finset.mem_univ _, ?_⟩
          dsimp only [g₁]
          rw [dite_eq_right hw]
      · intro heq
        have hj₀_mem : j₀ ∈ (Finset.univ.image f) \ (Finset.univ.image g) :=
          Finset.mem_sdiff.mpr ⟨hj₀f, hj₀_not_g⟩
        rw [← heq] at hj₀_mem
        have hj₀_in_g₁ : j₀ ∈ Finset.univ.image g₁ := by
          refine Finset.mem_image.mpr ⟨u₀.castSucc, Finset.mem_univ _, ?_⟩
          dsimp only [g₁]
          simp only [Fin.val_castSucc]
          have hu₀_in : u₀ ∈ V :=
            hseq0 ▸ Finset.mem_image_of_mem seq (Finset.mem_univ (⟨0, by omega⟩ : Fin L))
          rw [dite_eq_left u₀.2, ite_eq_left hu₀_in]
          exact hu₀
        exact (Finset.mem_sdiff.mp hj₀_mem).2 hj₀_in_g₁
    have hlt : deficit g₁ < deficit g := Finset.card_lt_card hssub
    have hge : deficit g ≤ deficit g₁ :=
      hgmin g₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₁_opt⟩)
    omega

/-- Alternating-path distance bound: for any two injective partial matchings `f : Fin m → Fin n`
and `g : Fin (m + 1) → Fin n` with `image f ⊆ image g`, the unique newly added server
`jStar ∈ image g \ image f` satisfies `|r m - s jStar| ≤ cost(f) + cost(g)`. -/
private theorem kmv_step_cost_bound {n m : ℕ} {s : Fin n → ℝ} {r : Fin (m + 1) → ℝ}
    {f : Fin m → Fin n} {g : Fin (m + 1) → Fin n}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hsub : Finset.univ.image f ⊆ Finset.univ.image g)
    {jStar : Fin n} (hjStar : jStar ∈ (Finset.univ.image g) \ (Finset.univ.image f)) :
    |r (Fin.last m) - s jStar| ≤
      partialCost s (fun u ↦ r u.castSucc) f + partialCost s r g := by
  have hcard_sdiff : ((Finset.univ.image g) \ (Finset.univ.image f)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hg,
      Finset.card_image_of_injective _ hf, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  have huniq : ∀ j ∈ (Finset.univ.image g) \ (Finset.univ.image f), j = jStar := by
    intro j hj
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard_sdiff
    rw [hx, Finset.mem_singleton] at hj hjStar
    exact hj.trans hjStar.symm
  have hcost_f_nn : 0 ≤ partialCost s (fun u ↦ r u.castSucc) f :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hlast_in : g (Fin.last m) ∈ Finset.univ.image f
  · obtain ⟨u₀, _, hu₀⟩ := Finset.mem_image.mp hlast_in
    have hstart : ∀ v : Fin m, g v.castSucc ≠ f u₀ := fun v hv ↦
      Fin.castSucc_ne_last v (hg (hv.trans hu₀))
    obtain ⟨L, hL1, hLm, seq, hseq0, hseq_inj, hseq_step, hseq_end⟩ :=
      altWalk_terminate hg u₀ hstart
    have hend_eq : g (seq ⟨L - 1, by omega⟩).castSucc = jStar := by
      refine huniq _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem g (Finset.mem_univ _), ?_⟩)
      intro hmem
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
      exact hseq_end u hu
    have hwalk_tri : ∀ k : ℕ, (hk : k < L) →
        |r (Fin.last m) - s (g (seq ⟨k, hk⟩).castSucc)| ≤
          |r (Fin.last m) - s (g (Fin.last m))| +
          ∑ p : Fin (k + 1),
            (|r (seq ⟨p.1, by omega⟩).castSucc - s (f (seq ⟨p.1, by omega⟩))| +
             |r (seq ⟨p.1, by omega⟩).castSucc - s (g (seq ⟨p.1, by omega⟩).castSucc)|) := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [Fin.sum_univ_one]
        simp only [Fin.val_zero]
        have hseq0' : f (seq ⟨0, hk⟩) = g (Fin.last m) := by
          have : (⟨0, hk⟩ : Fin L) = ⟨0, by omega⟩ := rfl
          rw [this, hseq0, hu₀]
        have htri1 := abs_sub_le (r (Fin.last m)) (s (g (Fin.last m)))
          (s (g (seq ⟨0, hk⟩).castSucc))
        have htri2 : |s (g (Fin.last m)) - s (g (seq ⟨0, hk⟩).castSucc)| ≤
            |r (seq ⟨0, hk⟩).castSucc - s (f (seq ⟨0, hk⟩))| +
            |r (seq ⟨0, hk⟩).castSucc - s (g (seq ⟨0, hk⟩).castSucc)| := by
          rw [← hseq0', abs_sub_comm (r (seq ⟨0, hk⟩).castSucc) (s (f (seq ⟨0, hk⟩)))]
          exact abs_sub_le (s (f (seq ⟨0, hk⟩))) (r (seq ⟨0, hk⟩).castSucc)
            (s (g (seq ⟨0, hk⟩).castSucc))
        linarith
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hlink : f (seq ⟨k + 1, hk⟩) = g (seq ⟨k, by omega⟩).castSucc := hseq_step k hk
        have htri1 := abs_sub_le (r (Fin.last m)) (s (g (seq ⟨k, by omega⟩).castSucc))
          (s (g (seq ⟨k + 1, hk⟩).castSucc))
        have htri2 : |s (g (seq ⟨k, by omega⟩).castSucc) - s (g (seq ⟨k + 1, hk⟩).castSucc)| ≤
            |r (seq ⟨k + 1, hk⟩).castSucc - s (f (seq ⟨k + 1, hk⟩))| +
            |r (seq ⟨k + 1, hk⟩).castSucc - s (g (seq ⟨k + 1, hk⟩).castSucc)| := by
          rw [← hlink, abs_sub_comm (r (seq ⟨k + 1, hk⟩).castSucc) (s (f (seq ⟨k + 1, hk⟩)))]
          exact abs_sub_le (s (f (seq ⟨k + 1, hk⟩))) (r (seq ⟨k + 1, hk⟩).castSucc)
            (s (g (seq ⟨k + 1, hk⟩).castSucc))
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        linarith
    have hL_bound := hwalk_tri (L - 1) (by omega)
    rw [hend_eq] at hL_bound
    have hsum_le :
        ∑ p : Fin (L - 1 + 1),
          (|r (seq ⟨p.1, by omega⟩).castSucc - s (f (seq ⟨p.1, by omega⟩))| +
           |r (seq ⟨p.1, by omega⟩).castSucc - s (g (seq ⟨p.1, by omega⟩).castSucc)|) ≤
        ∑ u : Fin m, (|r u.castSucc - s (f u)| + |r u.castSucc - s (g u.castSucc)|) := by
      let emb : Fin (L - 1 + 1) ↪ Fin m :=
        ⟨fun p ↦ seq ⟨p.1, by omega⟩, fun a b hab ↦
          Fin.ext (congrArg (Fin.val : Fin L → ℕ) (hseq_inj hab))⟩
      have h1 :
          ∑ p : Fin (L - 1 + 1),
            (|r (seq ⟨p.1, by omega⟩).castSucc - s (f (seq ⟨p.1, by omega⟩))| +
             |r (seq ⟨p.1, by omega⟩).castSucc - s (g (seq ⟨p.1, by omega⟩).castSucc)|) =
          ∑ u ∈ Finset.univ.map emb,
            (|r u.castSucc - s (f u)| + |r u.castSucc - s (g u.castSucc)|) := by
        rw [Finset.sum_map]
        rfl
      rw [h1]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Finset.sum_add_distrib (f := fun u : Fin m ↦ |r u.castSucc - s (f u)|)] at hsum_le
    unfold partialCost
    rw [Fin.sum_univ_castSucc (f := fun w ↦ |r w - s (g w)|)]
    dsimp only
    linarith
  · have hlast_eq : g (Fin.last m) = jStar :=
      huniq _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem g (Finset.mem_univ _), hlast_in⟩)
    rw [← hlast_eq]
    have hle : |r (Fin.last m) - s (g (Fin.last m))| ≤ partialCost s r g :=
      Finset.single_le_sum (f := fun w ↦ |r w - s (g w)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (Fin.last m))
    linarith

/-- Online prefix-recursive chain of nested minimum-cost partial matchings. -/
private noncomputable def kmvChain {n : ℕ} (s : Fin n → ℝ) :
    (m : ℕ) → m ≤ n → (r : Fin m → ℝ) → { f : Fin m → Fin n // IsPartialOpt s r f }
  | 0, _, _ => ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun _ _ ↦ by simp [partialCost]⟩
  | m + 1, hm, r =>
    let prev := kmvChain s m (by omega) (fun u ↦ r u.castSucc)
    let hex := exists_partialOpt_extend hm s r prev.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

/-- The server image of `kmvChain` grows by inclusion at every step. -/
private theorem kmvChain_image_subset {n m : ℕ} (hm : m + 1 ≤ n)
    (s : Fin n → ℝ) (r : Fin (m + 1) → ℝ) :
    Finset.univ.image (kmvChain s m (by omega) (fun u ↦ r u.castSucc)).1 ⊆
      Finset.univ.image (kmvChain s (m + 1) hm r).1 := by
  exact (Classical.choose_spec (exists_partialOpt_extend hm s r
    (kmvChain s m (by omega) (fun u ↦ r u.castSucc)).2)).2

/-- Monotonicity of server images along `kmvChain`. -/
private theorem kmvChain_image_mono {n : ℕ} (s r : Fin n → ℝ)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    Finset.univ.image (kmvChain s a (by omega) (fun u ↦ r ⟨u.1, by omega⟩)).1 ⊆
      Finset.univ.image (kmvChain s b hb (fun u ↦ r ⟨u.1, by omega⟩)).1 := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact Finset.Subset.refl _
  | succ k ih =>
    by_cases hak : a ≤ k
    · exact Finset.Subset.trans (ih hak (by omega))
        (kmvChain_image_subset hb s (fun u ↦ r ⟨u.1, by omega⟩))
    · have ha_eq : a = k + 1 := by omega
      subst ha_eq
      exact Finset.Subset.refl _

/-- Unique newly introduced server at step `i` of the KMV permutation algorithm. -/
private theorem kmvStep_sdiff_nonempty {n : ℕ} (i : Fin n) (s : Fin n → ℝ)
    (reqPrefix : Fin (i.1 + 1) → ℝ) :
    ((Finset.univ.image (kmvChain s (i.1 + 1) i.2 reqPrefix).1) \
      (Finset.univ.image (kmvChain s i.1 (by omega)
        (fun u ↦ reqPrefix u.castSucc)).1)).Nonempty := by
  have hsub := kmvChain_image_subset i.2 s reqPrefix
  have hcard :
      ((Finset.univ.image (kmvChain s (i.1 + 1) i.2 reqPrefix).1) \
        (Finset.univ.image (kmvChain s i.1 (by omega)
          (fun u ↦ reqPrefix u.castSucc)).1)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub,
      Finset.card_image_of_injective _ (kmvChain s (i.1 + 1) i.2 reqPrefix).2.1,
      Finset.card_image_of_injective _ (kmvChain s i.1 (by omega) _).2.1,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  exact Finset.card_pos.mp (by omega)

/-- The Khuller–Mitchell–Vazirani / Kalyanasundaram–Pruhs permutation algorithm (`OnlineAlg`),
matching each arriving request `r_i` to the unique newly included server in a nested sequence of
minimum-cost partial matchings (`main.tex:45`). -/
noncomputable def permutationAlg : OnlineAlg where
  step i s reqPrefix :=
    Classical.choose (kmvStep_sdiff_nonempty i s reqPrefix)

/-- `permutationAlg` is a valid advice-free online matching algorithm. -/
theorem permutationAlg_valid : permutationAlg.Valid := by
  rw [OnlineAlg.valid_iff]
  intro n s r _
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro i j hij
  by_contra hne
  have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := by
    have : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    omega
  have hmem : ∀ u : Fin n,
      permutationAlg.run s r u ∈
        (Finset.univ.image (kmvChain s (u.1 + 1) u.2 (fun v ↦ r ⟨v.1, by omega⟩)).1) \
        (Finset.univ.image (kmvChain s u.1 (by omega) (fun v ↦ r ⟨v.1, by omega⟩)).1) := by
    intro u
    rw [OnlineAlg.run_apply]
    exact Classical.choose_spec (kmvStep_sdiff_nonempty u s (fun v ↦ r ⟨v.1, by omega⟩))
  rcases hlt_or with hlt | hlt
  · have hi_in := (Finset.mem_sdiff.mp (hmem i)).1
    have hj_not := (Finset.mem_sdiff.mp (hmem j)).2
    have hsub := kmvChain_image_mono s r (show i.1 + 1 ≤ j.1 by omega) (by omega)
    exact hj_not (hsub (hij ▸ hi_in))
  · have hj_in := (Finset.mem_sdiff.mp (hmem j)).1
    have hi_not := (Finset.mem_sdiff.mp (hmem i)).2
    have hsub := kmvChain_image_mono s r (show j.1 + 1 ≤ i.1 by omega) (by omega)
    exact hi_not (hsub (hij.symm ▸ hj_in))

/-- Every prefix minimum-cost partial matching costs at most `optimalCost s r`. -/
private theorem partialCost_kmvChain_le_optimalCost {n m : ℕ} (hm : m ≤ n)
    (s r : Fin n → ℝ) :
    partialCost s (fun u : Fin m ↦ r ⟨u.1, by omega⟩)
      (kmvChain s m hm (fun u : Fin m ↦ r ⟨u.1, by omega⟩)).1 ≤ optimalCost s r := by
  obtain ⟨π, hπ⟩ := exists_optimalMatching s r
  rw [← isOptimalMatching_iff_cost_eq.mp hπ, matchingCost_eq_sum]
  let g : Fin m → Fin n := fun u ↦ π ⟨u.1, by omega⟩
  have hg_inj : Function.Injective g := fun a b hab ↦
    Fin.ext (congrArg (Fin.val : Fin n → ℕ) (π.injective hab))
  have hopt := (kmvChain s m hm (fun u : Fin m ↦ r ⟨u.1, by omega⟩)).2.2 g hg_inj
  refine le_trans hopt ?_
  let emb : Fin m ↪ Fin n :=
    ⟨fun u ↦ ⟨u.1, by omega⟩, fun a b hab ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)⟩
  have h1 : partialCost s (fun u : Fin m ↦ r ⟨u.1, by omega⟩) g =
      ∑ i ∈ Finset.univ.map emb, |r i - s (π i)| := by
    unfold partialCost
    rw [Finset.sum_map]
    rfl
  rw [h1]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _

/-- `permutationAlg` is `(2n - 1, 0)`-competitive on all monotone server instances
(Khuller–Mitchell–Vazirani 1994, cited in `main.tex:45`). -/
theorem permutationAlg_isCompetitive :
    permutationAlg.IsCompetitive (fun n ↦ ((2 * n - 1 : ℕ) : ℝ)) 0 := by
  rw [OnlineAlg.isCompetitive_iff]
  refine ⟨permutationAlg_valid, le_rfl, fun {n} s r hs ↦ ?_⟩
  cases n with
  | zero =>
    rw [matchingCost_eq_sum, optimalCost_eq_sum_sort hs]
    simp
  | succ m =>
    rw [matchingCost_eq_sum, add_zero]
    have hstep : ∀ i : Fin (m + 1),
        |r i - s (permutationAlg.matching permutationAlg_valid s r hs i)| ≤
          if i.1 = 0 then optimalCost s r else 2 * optimalCost s r := by
      intro i
      rw [OnlineAlg.matching_apply, OnlineAlg.run_apply]
      let fPrev := kmvChain s i.1 (by omega) (fun v ↦ r ⟨v.1, by omega⟩)
      let fCur := kmvChain s (i.1 + 1) i.2 (fun v ↦ r ⟨v.1, by omega⟩)
      have hjStar : permutationAlg.step i s (fun v ↦ r ⟨v.1, by omega⟩) ∈
          (Finset.univ.image fCur.1) \ (Finset.univ.image fPrev.1) :=
        Classical.choose_spec (kmvStep_sdiff_nonempty i s (fun v ↦ r ⟨v.1, by omega⟩))
      have htri := kmv_step_cost_bound (s := s)
        (r := fun v : Fin (i.1 + 1) ↦ r ⟨v.1, by omega⟩)
        fPrev.2.1 fCur.2.1 (kmvChain_image_subset i.2 s (fun v ↦ r ⟨v.1, by omega⟩)) hjStar
      have hcur_le : partialCost s (fun v : Fin (i.1 + 1) ↦ r ⟨v.1, by omega⟩) fCur.1 ≤
          optimalCost s r := partialCost_kmvChain_le_optimalCost i.2 s r
      have hlast_eq : (⟨(Fin.last i.1).1, by omega⟩ : Fin (m + 1)) = i := Fin.ext rfl
      rw [hlast_eq] at htri
      simp only [Fin.val_castSucc] at htri
      split_ifs with hi0
      · have hprev0 : partialCost s (fun u : Fin i.1 ↦ r ⟨u.1, by omega⟩) fPrev.1 = 0 := by
          unfold partialCost
          have hfin : IsEmpty (Fin i.1) := by rw [hi0]; infer_instance
          exact Finset.sum_eq_zero fun x _ ↦ hfin.elim x
        linarith
      · have hprev_le : partialCost s (fun u : Fin i.1 ↦ r ⟨u.1, by omega⟩) fPrev.1 ≤
            optimalCost s r := partialCost_kmvChain_le_optimalCost (by omega) s r
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep i
    have hrhs : (∑ i : Fin (m + 1), if i.1 = 0 then optimalCost s r else 2 * optimalCost s r) =
        ((2 * (m + 1) - 1 : ℕ) : ℝ) * optimalCost s r := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnat : ((2 * (m + 1) - 1 : ℕ) : ℝ) = 1 + 2 * (m : ℝ) := by
        have : 2 * (m + 1) - 1 = 1 + 2 * m := by omega
        rw [this]
        push_cast
        ring
      rw [hnat]
      ring
    linarith

/-! ### Part 2: Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Monotonicity of the KMV competitive ratio `n ↦ (2 * n - 1 : ℕ)`. -/
theorem kmvRatio_monotone : Monotone (fun n : ℕ ↦ ((2 * n - 1 : ℕ) : ℝ)) := by
  intro a b hab
  dsimp only
  exact_mod_cast (by omega : 2 * a - 1 ≤ 2 * b - 1)

/-- Quadratic growth bound `2n - 1 ≤ 2 n^2` for the KMV competitive ratio. -/
theorem kmvRatio_le_quad (m : ℕ) : ((2 * m - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
  cases m with
  | zero => simp
  | succ k =>
    have hnat : 2 * (k + 1) - 1 ≤ 2 * (k + 1) ^ 2 := by
      have : 2 * (k + 1) ≤ 2 * (k + 1) ^ 2 := by nlinarith
      omega
    exact_mod_cast hnat

/-- Joint non-degenerate witness inhabiting all hypotheses of Theorem 5, Corollary 6, and Theorem 7
simultaneously on a concrete `n = 4, k = 2, N = 16` instance using `permutationAlg`. -/
theorem witness_section3_joint :
    let s : Fin 4 → ℝ := ![1, 3, 10, 15]
    let rInt : Fin 4 → ℤ := ![2, 12, 1, 14]
    let r : Fin 4 → ℝ := ![1.5, 11.25, 0.5, 14.75]
    (∃ φ pos π,
      (algorithmDivide permutationAlg 2 16).HasRun s (fun i ↦ (rInt i : ℝ)) φ pos π ∧
      matchingCost s (fun i ↦ (rInt i : ℝ)) π ≤
        ((2 * (4 / 2) - 1 : ℕ) : ℝ) * optimalCost s (fun i ↦ (rInt i : ℝ)) + 2 * 0 ∧
      pos (Fin.last 4) ≤ divideAdviceBits 4 2 16) ∧
    (∃ φ pos π,
      (algorithmDivide permutationAlg 2 (4 ^ 2)).HasRun s (fun i ↦ (rInt i : ℝ)) φ pos π ∧
      matchingCost s (fun i ↦ (rInt i : ℝ)) π ≤
        ((2 * (4 / 2) - 1 : ℕ) : ℝ) * optimalCost s (fun i ↦ (rInt i : ℝ)) + 2 * 0 ∧
      (pos (Fin.last 4) : ℝ) ≤ (4 * (2 : ℝ) + 11) * (2 : ℝ) * Real.logb 2 (4 : ℝ)) ∧
    (∃ φ pos π,
      (algorithmRescale permutationAlg 2).HasRun s r φ pos π ∧
      matchingCost s r π ≤
        ((2 * (4 / 2) - 1 : ℕ) : ℝ) * optimalCost s r + (2 + 1 + 0) ∧
      (pos (Fin.last 4) : ℝ) ≤
        55 * (2 : ℝ) * (Real.logb 2 (max 1 (s 3 - s 0)) + Real.logb 2 (4 : ℝ))) := by
  intro s rInt r
  have hs : Monotone s := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [s] <;> norm_num
  have hs0 : (1 : ℝ) ≤ s ⟨0, by omega⟩ := by simp [s]
  have hsN : s ⟨4 - 1, by omega⟩ ≤ (16 : ℝ) - 1 := by simp [s]; norm_num
  have hsN_pow : s ⟨4 - 1, by omega⟩ ≤ ((4 ^ 2 : ℕ) : ℝ) - 1 := by simp [s]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact theorem_divide_competitive_of_dvd permutationAlg_isCompetitive kmvRatio_monotone
      (by omega : 1 ≤ 2) (by omega : 2 ≤ 4) ⟨2, rfl⟩ (by omega : 2 ≤ 16) hs hs0 hsN rInt
  · exact corollary_divide_poly_N_of_dvd permutationAlg_isCompetitive kmvRatio_monotone
      (by omega : 2 ≤ 4) (by omega : 1 ≤ 2) (by omega : 2 ≤ 4) ⟨2, rfl⟩ (by omega : 1 ≤ 2)
      hs hs0 hsN_pow rInt
  · exact theorem_rescale_competitive_of_dvd permutationAlg_isCompetitive kmvRatio_monotone
      (by norm_num : (0 : ℝ) ≤ 2) kmvRatio_le_quad
      (by omega : 2 ≤ 4) (by omega : 1 ≤ 2) (by omega : 2 ≤ 4) ⟨2, rfl⟩ hs r

/-! ### Part 3: Section 3 Edge-Case Witnesses (`README.md ## Formalization Notes`) -/

/-- Witness for `main.tex:196-227`: on `s = (1, 2, 10, 11)` (`N = 12, k = 2`) and
`r = (-10, -5, -1, 5)`, the leftmost crossing request in `B_1 = (-∞, 6]` is `-1 < 0`. Setting
`q_{1, R} := -∞` and marking the first two arriving requests `(-10, -5)` in `(-∞, 6]` yields split
cost `41 > 35 = optimalCost s r`, whereas clamping requests `≤ 0` to `0` preserves exact optimality
`35` via Proposition 2 (`optimalCost_partition_eq`). -/
theorem divide_boundary_split_suboptimal :
    let s : Fin 4 → ℝ := ![1, 2, 10, 11]
    let r : Fin 4 → ℝ := ![-10, -5, -1, 5]
    Monotone s ∧ 1 ≤ s 0 ∧ s 3 ≤ (12 : ℝ) - 1 ∧
    optimalCost s r = 35 ∧
    optimalCost (![10, 11] : Fin 2 → ℝ) ![-10, -5] +
      optimalCost (![1, 2] : Fin 2 → ℝ) ![-1, 5] = 41 ∧
    optimalCost s r <
      optimalCost (![10, 11] : Fin 2 → ℝ) ![-10, -5] +
        optimalCost (![1, 2] : Fin 2 → ℝ) ![-1, 5] := by
  intro s r
  have hs : Monotone s := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [s] <;> norm_num
  have hr : Monotone r := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [r] <;> norm_num
  have hsM : Monotone (![10, 11] : Fin 2 → ℝ) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all; norm_num
  have hrM : Monotone (![-10, -5] : Fin 2 → ℝ) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all; norm_num
  have hsU : Monotone (![1, 2] : Fin 2 → ℝ) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hrU : Monotone (![-1, 5] : Fin 2 → ℝ) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all; norm_num
  have hopt_of_mono : ∀ {m : ℕ} (u v : Fin m → ℝ), Monotone u → Monotone v →
      optimalCost u v = ∑ i : Fin m, |v i - u i| := by
    intro m u v hu hv
    rw [optimalCost_eq_sum_sort hu (r := v)]
    have hsort : v ∘ Tuple.sort v = v ∘ (Equiv.refl (Fin m)) :=
      Tuple.unique_monotone (Tuple.monotone_sort v) hv
    congr 1
    ext i
    exact congrArg (fun x ↦ |x - u i|) (congrFun hsort i)
  have hopt : optimalCost s r = 35 := by
    rw [hopt_of_mono s r hs hr, Fin.sum_univ_four]
    norm_num [s, r]
  have hoptM : optimalCost (![10, 11] : Fin 2 → ℝ) ![-10, -5] = 36 := by
    rw [hopt_of_mono _ _ hsM hrM, Fin.sum_univ_two]
    norm_num
  have hoptU : optimalCost (![1, 2] : Fin 2 → ℝ) ![-1, 5] = 5 := by
    rw [hopt_of_mono _ _ hsU hrU, Fin.sum_univ_two]
    norm_num
  refine ⟨hs, by norm_num [s], by norm_num [s], hopt, by linarith, by linarith⟩

/-- Witness for `main.tex:223-226, 250`: on marked subproblem `sM = (1, 5, 9)` and
`rM = (5, 5, 6)` (arising inside `DIVIDE_4` on `s = (1, 5, 5, 9)` and `r = (5, 5, 5, 6)` where
`r_0 = 5` crosses left to `1`, `r_2 = 5` crosses right to `5`, and `r_3 = 6` crosses right to `9`),
running `algorithmLR` with the static direction tape (`r_0` bit `0` deleted because `LR` matches
`r_0 = 5` to `s = 5` with `0` bits, leaving bit `1` for `r_2 = 5`) produces cost `9 > 7 = OPT`. -/
theorem lr_static_bit_suboptimal_on_coincident :
    let sM : Fin 3 → ℝ := ![1, 5, 9]
    let rM : Fin 3 → ℝ := ![5, 5, 6]
    Monotone sM ∧
    optimalCost sM rM = 7 ∧
    ∃ (φ : ℕ → Bool) (pos : Fin 4 → ℕ) (π : Equiv.Perm (Fin 3)),
      algorithmLR.HasRun sM rM φ pos π ∧
      π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0 ∧
      matchingCost sM rM π = 9 ∧
      optimalCost sM rM < matchingCost sM rM π := by
  intro sM rM
  have hsM : Monotone sM := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [sM]
    norm_num
  have hrM : Monotone rM := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [rM]
    all_goals norm_num
  have hopt : optimalCost sM rM = 7 := by
    rw [optimalCost_eq_sum_sort hsM (r := rM)]
    have hsort : rM ∘ Tuple.sort rM = rM ∘ (Equiv.refl (Fin 3)) :=
      Tuple.unique_monotone (Tuple.monotone_sort rM) hrM
    have hsum : ∑ i : Fin 3, |rM (Tuple.sort rM i) - sM i| = ∑ i : Fin 3, |rM i - sM i| :=
      Finset.sum_congr rfl fun i _ ↦ congrArg (fun x ↦ |x - sM i|) (congrFun hsort i)
    rw [hsum, Fin.sum_univ_three]
    norm_num [sM, rM]
  -- Construct the exact execution of algorithmLR on (sM, rM) taking bit `true` at step 1
  have h0_not_need : ¬ lrNeedsBit sM Finset.univ (rM 0) := by
    intro hneed
    exact (lrNeedsBit_iff.mp hneed).1
      ⟨1, mem_lrEqSet.mpr ⟨Finset.mem_univ _, by norm_num [sM, rM]⟩⟩
  have h0_eq : lrStepNoBit sM Finset.univ (rM 0) Finset.univ_nonempty = 1 := by
    have heq_ne : (lrEqSet sM Finset.univ (rM 0)).Nonempty :=
      ⟨1, mem_lrEqSet.mpr ⟨Finset.mem_univ _, by norm_num [sM, rM]⟩⟩
    have hset : lrEqSet sM Finset.univ (rM 0) = {1} := by
      ext j
      rw [mem_lrEqSet, Finset.mem_singleton]
      fin_cases j <;> norm_num [sM, rM]
    have hmin_mem : minServer sM (lrEqSet sM Finset.univ (rM 0)) heq_ne ∈ ({1} : Finset (Fin 3)) :=
      hset ▸ minServer_mem sM (lrEqSet sM Finset.univ (rM 0)) heq_ne
    rw [lrStepNoBit_of_eq sM Finset.univ (rM 0) Finset.univ_nonempty heq_ne]
    exact Finset.mem_singleton.mp hmin_mem
  let s1 : Fin 2 → ℝ := sM ∘ (1 : Fin 3).succAbove
  let r1 : Fin 2 → ℝ := rM ∘ Fin.succ
  have hs1_0 : s1 0 = 1 := by norm_num [s1, sM, Fin.succAbove]
  have hs1_1 : s1 1 = 9 := by norm_num [s1, sM, Fin.succAbove]
  have hr1_0 : r1 0 = 5 := by norm_num [r1, rM]
  have h1_need : lrNeedsBit s1 Finset.univ (r1 0) := by
    rw [lrNeedsBit_iff]
    refine ⟨?_, ⟨0, mem_lrLtSet.mpr ⟨Finset.mem_univ _, by linarith⟩⟩,
      ⟨1, mem_lrGtSet.mpr ⟨Finset.mem_univ _, by linarith⟩⟩⟩
    rintro ⟨j, hj⟩
    have := (mem_lrEqSet.mp hj).2
    fin_cases j
    · change s1 0 = r1 0 at this; linarith
    · change s1 1 = r1 0 at this; linarith
  have h1_gt : lrStepWithBit s1 Finset.univ (r1 0) h1_need true = 1 := by
    have hset : lrGtSet s1 Finset.univ (r1 0) = {1} := by
      ext j
      rw [mem_lrGtSet, Finset.mem_singleton]
      fin_cases j
      · dsimp only
        simp only [Finset.mem_univ, true_and]
        change r1 0 < s1 0 ↔ (0 : Fin 2) = 1
        constructor <;> intro h
        · linarith
        · exact nomatch h
      · dsimp only
        simp only [Finset.mem_univ, true_and]
        change r1 0 < s1 1 ↔ (1 : Fin 2) = 1
        constructor <;> intro _
        · rfl
        · linarith
    have hmin_mem : minServer s1 (lrGtSet s1 Finset.univ (r1 0)) (lrNeedsBit_iff.mp h1_need).2.2 ∈
        ({1} : Finset (Fin 2)) :=
      hset ▸ minServer_mem s1 (lrGtSet s1 Finset.univ (r1 0)) (lrNeedsBit_iff.mp h1_need).2.2
    rw [lrStepWithBit_true]
    exact Finset.mem_singleton.mp hmin_mem
  let s2 : Fin 1 → ℝ := s1 ∘ (1 : Fin 2).succAbove
  let r2 : Fin 1 → ℝ := r1 ∘ Fin.succ
  have hrun0 : algorithmLR.HasRun (s2 ∘ (0 : Fin 1).succAbove) (r2 ∘ Fin.succ)
      (fun _ ↦ true) (fun _ ↦ 0) (1 : Equiv.Perm (Fin 0)) :=
    OnlineAdviceAlg.HasRun.mk rfl (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  have h2_not_need : ¬ lrNeedsBit s2 Finset.univ (r2 0) := by
    intro hneed
    obtain ⟨j1, hj1⟩ := (lrNeedsBit_iff.mp hneed).2.1
    obtain ⟨j2, hj2⟩ := (lrNeedsBit_iff.mp hneed).2.2
    have h1 := (mem_lrLtSet.mp hj1).2
    have h2 := (mem_lrGtSet.mp hj2).2
    have : j1 = j2 := Subsingleton.elim j1 j2
    subst this
    linarith
  have h2_eq : lrStepNoBit s2 Finset.univ (r2 0) Finset.univ_nonempty = 0 :=
    Subsingleton.elim _ _
  obtain ⟨φ2, pos2, hrun2⟩ := algorithmLR_hasRun_cons s2 r2 none 0
    (Or.inr ⟨h2_not_need, rfl, h2_eq.symm⟩) hrun0
  obtain ⟨φ1, pos1, hrun1⟩ := algorithmLR_hasRun_cons s1 r1 (some true) 1
    (Or.inl ⟨h1_need, true, rfl, h1_gt.symm⟩) hrun2
  obtain ⟨φ0, pos0, hrun_full⟩ := algorithmLR_hasRun_cons sM rM none 1
    (Or.inr ⟨h0_not_need, rfl, h0_eq.symm⟩) hrun1
  let π : Equiv.Perm (Fin 3) := consPerm 1 (consPerm 1 (consPerm 0 1))
  have hπ0 : π 0 = 1 := by simp [π, consPerm_zero]
  have hπ1 : π 1 = 2 := by
    change consPerm 1 (consPerm 1 (consPerm 0 1)) (Fin.succ 0) = 2
    rw [consPerm_succ, consPerm_zero]
    rfl
  have hπ2 : π 2 = 0 := by
    change consPerm 1 (consPerm 1 (consPerm 0 1)) (Fin.succ (Fin.succ 0)) = 0
    rw [consPerm_succ, consPerm_succ, consPerm_zero]
    rfl
  have hcost : matchingCost sM rM π = 9 := by
    rw [matchingCost_eq_sum, Fin.sum_univ_three, hπ0, hπ1, hπ2]
    norm_num [sM, rM]
  exact ⟨hsM, hopt, φ0, pos0, π, hrun_full, hπ0, hπ1, hπ2, hcost, by linarith⟩

/-- Witness for `main.tex:258`: on `n = 2`, `s = (0, 1)`, the rescaled last server is `s'_2 = 9`,
exceeding the paper's `⌈s'_2 - s'_1⌉₊ - 2 = 6` (and `(6 : ℝ) - 1 = 5`), whereas `rescaleN s = 10`
satisfies `s'_2 = 9 ≤ rescaleN s - 1`. -/
theorem rescale_N_minus_two_invalid :
    let s : Fin 2 → ℝ := ![0, 1]
    Monotone s ∧
    rescaleServer s 0 = 1 ∧
    rescaleServer s 1 = 9 ∧
    ⌈rescaleServer s 1 - rescaleServer s 0⌉₊ - 2 = 6 ∧
    ((⌈rescaleServer s 1 - rescaleServer s 0⌉₊ - 2 : ℕ) : ℝ) < rescaleServer s 1 ∧
    rescaleN s = 10 ∧
    rescaleServer s 1 ≤ (rescaleN s : ℝ) - 1 := by
  intro s
  have hs : Monotone s := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [s]
  have h0 : rescaleServer s 0 = 1 := by
    rw [rescaleServer_apply]
    norm_num [s]
  have h1 : rescaleServer s 1 = 9 := by
    rw [rescaleServer_apply]
    norm_num [s]
  have hceil8 : ⌈(8 : ℝ)⌉₊ = 8 := by norm_num
  have hdiff : rescaleServer s 1 - rescaleServer s 0 = 8 := by linarith
  have hN : rescaleN s = 10 := by
    rw [rescaleN_of_pos (by omega : 1 ≤ 2)]
    have hval : ((2 : ℕ) : ℝ) ^ 3 * (s ⟨2 - 1, by omega⟩ - s ⟨0, by omega⟩) = 8 := by
      norm_num [s]
    rw [hval, hceil8]
  refine ⟨hs, h0, h1, ?_, ?_, hN, ?_⟩
  · rw [hdiff, hceil8]
  · rw [hdiff, hceil8, h1]; norm_num
  · rw [h1, hN]; norm_num

end Papers.arxiv_2408_11161
