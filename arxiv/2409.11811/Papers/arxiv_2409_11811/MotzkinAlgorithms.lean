module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Selig and Haoyue Zhu,
"Abelian and stochastic sandpile models on complete bipartite graphs",
arXiv:2409.11811 (v1), https://arxiv.org/abs/2409.11811.
Original paper copyright (c) 2024 Thomas Selig and Haoyue Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2409_11811/README.md.
-/

public import Papers.arxiv_2409_11811.Motzkin

/-!
# Algorithmic Bijections Between Labelled Motzkin Paths and Sorted Recurrent Configurations

Direct combinatorial construction, single-pass linear-time path-to-configuration algorithm, and
stack-based configuration-to-path algorithm for the bijection between $\{N, E\}$-labelled Motzkin
paths $\mathrm{LabMotz}_{m, n - 1}$ and sorted deterministically recurrent sandpile configurations
$\mathrm{DetSortedRec}_{m, n}$ on $K_{m, n}^0$, together with the area-level identity
$\mathrm{level}(c) = \mathrm{Area}(w(c))$.

## Main declarations

- `motzToBipartiteConfig`, `motzToConfig`, `motzToConfig_eq_symm`: direct combinatorial map
  $\mathrm{LabMotz}_{m, n - 1} \to \mathrm{DetSortedRec}_{m, n}$ and agreement with
  $\Phi^{-1} \circ \Xi^{-1}$.
- `MotzToDRState`, `motzToDRStep`, `algoMotzToDRLists`, `algoMotzToDRBipartiteConfig`,
  `algoMotzToDR`, `algoMotzToDR_eq_symm`: single-pass linear-time algorithm from
  $\mathrm{LabMotz}_{m, n - 1}$ to $\mathrm{DetSortedRec}_{m, n}$ and equivalence proof.
- `initTopStack`, `initBotStack`, `algoDRToMotzLoop`, `algoDRToMotzRaw`, `algoDRToMotzWord`,
  `algoDRToMotz`: stack-based inverse algorithm from $\mathrm{DetSortedRec}_{m, n}$ to
  $\mathrm{LabMotz}_{m, n - 1}$, together with its inner-loop and case-reduction identities.
- `algoDRToMotz_eq_comp`, `algoDRToMotzEquiv`, `level_eq_area_algoDRToMotz`: agreement of the
  stack-based map with $\Xi \circ \Phi$, bundled equivalence
  $\mathrm{DetSortedRec}_{m, n} \simeq \mathrm{LabMotz}_{m, n - 1}$, and the identity
  $\mathrm{level}(c) = \mathrm{Area}(w(c))$.
- `exaMotzToDR_properties`, `exaDRToMotzConfig`, `exaDRToMotz_properties`: concrete verifications
  on $\mathrm{LabMotz}_{5, 4}$, $\mathrm{ParaPoly}_{6, 5}$, and $K_{5, 5}^0$.

## Source correspondence

- `SSM_CompBip_ArXiv.tex` (`arXiv:2409.11811v1`):
  - `\label{def:motz_DR}` and following example: `motzToBipartiteConfig`, `motzToConfig`,
    `motzToConfig_eq_symm`, `exaMotzToDR_properties`.
  - `\label{algo:motz_DR}`, `\label{thm:bij_motz_DR}`: `MotzToDRState`, `motzToDRStep`,
    `algoMotzToDRLists`, `algoMotzToDR`, `algoMotzToDR_eq_symm`.
  - `\label{algo:DR_motz}`, `\label{thm:bij_DR_motz}`:
    `initTopStack`, `initBotStack`, `algoDRToMotzLoop`, `algoDRToMotzRaw`, `algoDRToMotzWord`,
    `algoDRToMotz`, `algoDRToMotz_eq_comp`, `algoDRToMotzEquiv`, `level_eq_area_algoDRToMotz`,
    `exaDRToMotzConfig`, `exaDRToMotz_properties`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11811

/-! ### 1. Direct bijection `LabMotz_{m, n - 1} → DetSortedRec_{m, n}` and single-pass algorithm -/

section MotzToConfig

/-- Direct configuration construction `motzToBipartiteConfig w : BipartiteConfig m n` from
`w : LabMotzkinPath m (n - 1)`:
- for `i : Fin m`, if `t` is the `i`-th step in `{D, H^E}`, `c^t_i` is the number of earlier steps
  `t' < t` in `{U, H^N}`;
- for `j : Fin (n - 1)`, if `t` is the `j`-th step in `{D, H^N}`, `c^b_j` is the number of
  earlier steps `t' < t` in `{U, H^E}`, and `c^b_{n - 1} = m`. -/
def motzToBipartiteConfig {m n : ℕ} (w : LabMotzkinPath m (n - 1)) :
    BipartiteConfig m n where
  top i :=
    let emb := Finset.orderEmbOfFin
      (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦ w.steps t = .down ∨ w.steps t = .horizE)
      w.card_down_or_horizE
    (Finset.univ.filter fun t' : Fin (m + (n - 1)) ↦
      t' < emb i ∧ (w.steps t' = .up ∨ w.steps t' = .horizN)).card
  bot j :=
    if hj : j.1 + 1 < n then
      let emb := Finset.orderEmbOfFin
        (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦ w.steps t = .down ∨ w.steps t = .horizN)
        w.card_down_or_horizN
      (Finset.univ.filter fun t' : Fin (m + (n - 1)) ↦
        t' < emb ⟨j.1, by omega⟩ ∧ (w.steps t' = .up ∨ w.steps t' = .horizE)).card
    else m

@[simp, grind =] theorem motzToBipartiteConfig_top {m n : ℕ}
    (w : LabMotzkinPath m (n - 1)) (i : Fin m) :
    (motzToBipartiteConfig w).top i =
      (Finset.univ.filter fun t' : Fin (m + (n - 1)) ↦
        t' < Finset.orderEmbOfFin
          (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦ w.steps t = .down ∨ w.steps t = .horizE)
          w.card_down_or_horizE i ∧
        (w.steps t' = .up ∨ w.steps t' = .horizN)).card := by rfl

@[simp, grind =] theorem motzToBipartiteConfig_bot {m n : ℕ}
    (w : LabMotzkinPath m (n - 1)) (j : Fin n) :
    (motzToBipartiteConfig w).bot j =
      if hj : j.1 + 1 < n then
        (Finset.univ.filter fun t' : Fin (m + (n - 1)) ↦
          t' < Finset.orderEmbOfFin
            (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦
              w.steps t = .down ∨ w.steps t = .horizN)
            w.card_down_or_horizN ⟨j.1, by omega⟩ ∧
          (w.steps t' = .up ∨ w.steps t' = .horizE)).card
      else m := by rfl

private theorem card_prefix_shifted_eq {m n : ℕ} [NeZero n]
    (Q : NEPath (m + 1) n) (q_ne : NEStep)
    (q_m : Fin (m + (n - 1)) → Bool) (bound : Fin (m + (n - 1)))
    (hq0 : Q.steps 0 = q_ne)
    (hmatch : ∀ t', Q.steps ⟨t'.1 + 1, by
      have := NeZero.pos n
      omega⟩ = q_ne ↔ q_m t' = true) :
    (Finset.univ.filter fun t' : Fin (m + (n - 1)) ↦ t' < bound ∧ q_m t' = true).card =
      (Finset.univ.filter fun s : Fin (m + 1 + n) ↦
        s.1 < bound.1 + 1 ∧ Q.steps s = q_ne).card - 1 := by
  have hn : 0 < n := NeZero.pos n
  let embShift : Fin (m + (n - 1)) ↪ Fin (m + 1 + n) :=
    ⟨fun t' ↦ ⟨t'.1 + 1, by omega⟩, fun _ _ h ↦ Fin.ext (by
      have := Fin.mk.inj h
      omega)⟩
  have hmap : (Finset.univ.filter fun t' : Fin (m + (n - 1)) ↦
      t' < bound ∧ q_m t' = true).map embShift =
      (Finset.univ.filter fun s : Fin (m + 1 + n) ↦
        s.1 < bound.1 + 1 ∧ Q.steps s = q_ne).erase 0 := by
    ext s
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨t', ⟨htlt, htw⟩, rfl⟩
      refine ⟨Fin.ne_of_val_ne ?_, ?_, (hmatch t').mpr htw⟩
      · change t'.1 + 1 ≠ 0
        omega
      · change t'.1 + 1 < bound.1 + 1
        exact Nat.add_lt_add_right htlt 1
    · rintro ⟨hs0, hslt, hsq⟩
      have hs_pos : 0 < s.1 := Nat.pos_of_ne_zero fun h ↦ hs0 (Fin.ext h)
      let t' : Fin (m + (n - 1)) := ⟨s.1 - 1, by omega⟩
      have hs_eq : s = ⟨t'.1 + 1, by omega⟩ := Fin.ext (by
        dsimp [t']
        omega)
      have ht'_lt : t' < bound := by
        change t'.1 < bound.1
        dsimp [t']
        omega
      exact ⟨t', ⟨ht'_lt, (hmatch t').mp (hs_eq ▸ hsq)⟩, hs_eq.symm⟩
  have h0_mem : (0 : Fin (m + 1 + n)) ∈
      Finset.univ.filter fun s : Fin (m + 1 + n) ↦ s.1 < bound.1 + 1 ∧ Q.steps s = q_ne :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_succ _, hq0⟩
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map, Finset.card_erase_of_mem h0_mem] at hcard
  exact hcard

private theorem orderEmb_snoc_eq {m n K : ℕ} [NeZero n]
    (Q : NEPath (m + 1) n) (q_ne : NEStep)
    (hcardQ : (Finset.univ.filter fun s : Fin (m + 1 + n) ↦ Q.steps s = q_ne).card = K + 1)
    (embW : Fin K ↪o Fin (m + (n - 1)))
    (hW : ∀ i : Fin K, Q.steps ⟨(embW i).1 + 1, by
      have := NeZero.pos n
      omega⟩ = q_ne)
    (hlast : Q.steps ⟨m + n, by
      have := NeZero.pos n
      omega⟩ = q_ne) (i : Fin K) :
    (Finset.orderEmbOfFin (Finset.univ.filter fun s : Fin (m + 1 + n) ↦ Q.steps s = q_ne)
      hcardQ i.castSucc).1 = (embW i).1 + 1 := by
  have hn : 0 < n := NeZero.pos n
  let embPre : Fin K ↪o Fin (m + 1 + n) :=
    OrderEmbedding.ofStrictMono (fun j ↦ ⟨(embW j).1 + 1, by omega⟩)
      (fun _ _ h ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_right (embW.strictMono h) 1))
  let embSnoc : Fin (K + 1) ↪o Fin (m + 1 + n) :=
    OrderEmbedding.ofStrictMono
      (Fin.snoc (α := fun _ ↦ Fin (m + 1 + n)) embPre ⟨m + n, by omega⟩)
      (by
        intro a b hab
        rcases Fin.eq_castSucc_or_eq_last a with ⟨i₁, rfl⟩ | rfl
        · rcases Fin.eq_castSucc_or_eq_last b with ⟨j₁, rfl⟩ | rfl
          · simp only [Fin.snoc_castSucc]
            exact embPre.strictMono (Fin.castSucc_lt_castSucc_iff.mp hab)
          · simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact Fin.mk_lt_mk.mpr (by omega)
        · exact absurd (lt_of_lt_of_le hab (Fin.le_last b)) (lt_irrefl _))
  have hrange : ∀ x : Fin (K + 1), embSnoc x ∈
      Finset.univ.filter fun s : Fin (m + 1 + n) ↦ Q.steps s = q_ne := by
    intro x
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Fin.eq_castSucc_or_eq_last x with ⟨k, rfl⟩ | rfl
    · change Q.steps (Fin.snoc (α := fun _ ↦ Fin (m + 1 + n)) embPre ⟨m + n, by omega⟩
        k.castSucc) = q_ne
      rw [Fin.snoc_castSucc]
      exact hW k
    · change Q.steps (Fin.snoc (α := fun _ ↦ Fin (m + 1 + n)) embPre ⟨m + n, by omega⟩
        (Fin.last K)) = q_ne
      rw [Fin.snoc_last]
      exact hlast
  have heq := (Finset.orderEmbOfFin_unique hcardQ hrange embSnoc.strictMono).symm
  have h1 := congrFun heq i.castSucc
  change Finset.orderEmbOfFin _ hcardQ i.castSucc =
    Fin.snoc (α := fun _ ↦ Fin (m + 1 + n)) embPre ⟨m + n, by omega⟩ i.castSucc at h1
  rw [h1, Fin.snoc_castSucc]
  rfl

/-- Agreement between `motzToBipartiteConfig w` and `(dukesLeBorgneEquiv m n).symm
((delestViennotEquiv m n).symm w)`. -/
theorem motzToBipartiteConfig_eq_symm {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) :
    motzToBipartiteConfig w =
      ((dukesLeBorgneEquiv m n).symm ((delestViennotEquiv m n).symm w)).1.1 := by
  have hn : 0 < n := NeZero.pos n
  let P := (delestViennotEquiv m n).symm w
  have hP_def : P = delestViennotOfMotz w := delestViennotEquiv_symm_apply w
  let embDW := Finset.orderEmbOfFin
    (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦ w.steps t = .down ∨ w.steps t = .horizE)
    w.card_down_or_horizE
  let embDN := Finset.orderEmbOfFin
    (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦ w.steps t = .down ∨ w.steps t = .horizN)
    w.card_down_or_horizN
  refine BipartiteConfig.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · simp only [motzToBipartiteConfig_top, dukesLeBorgneEquiv_symm_apply,
      dukesLeBorgneOfPolyomino_top]
    have hi_val := orderEmb_snoc_eq P.upper .east P.upper.card_east embDW
      (fun k ↦ by
        rw [hP_def, delestViennotOfMotz_upper_steps_succ]
        have hk := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ w.card_down_or_horizE k)).2
        rcases hk with h | h
        · rw [h]
          rfl
        · rw [h]
          rfl)
      (by rw [hP_def, delestViennotOfMotz_upper_steps_last]) i
    have hcard_u : P.upper.eastHeights i.castSucc =
        (Finset.univ.filter fun s : Fin (m + 1 + n) ↦
          s.1 < (embDW i).1 + 1 ∧ P.upper.steps s = .north).card := by
      have hcoord : (P.upper.coords (P.upper.eastStepIndex i.castSucc).castSucc).2 =
          P.upper.eastHeights i.castSucc := (P.upper.eastHeights_def i.castSucc).symm
      have hcast : (P.upper.eastStepIndex i.castSucc).castSucc =
          ⟨(embDW i).1 + 1, by omega⟩ := by
        ext
        rw [Fin.val_castSucc, NEPath.eastStepIndex_def]
        exact hi_val
      rw [hcast, P.upper.coords_snd_eq_card_northAbscissas] at hcoord
      rw [← hcoord]
      refine Finset.card_bij (fun y _ ↦ P.upper.northStepIndex y)
        (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨by
            rw [P.upper.northStepIndex_val]
            exact (Finset.mem_filter.mp hy).2,
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P.upper.card_north y)).2⟩⟩)
        (fun _ _ _ _ h ↦ P.upper.northStepIndex.injective h) (fun s hs ↦ by
          have hs' := (Finset.mem_filter.mp hs).2
          have hmem : s ∈ Finset.map P.upper.northStepIndex.toEmbedding Finset.univ := by
            rw [NEPath.northStepIndex_def]
            simpa using hs'.2
          rcases Finset.mem_map.mp hmem with ⟨y, -, rfl⟩
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [← P.upper.northStepIndex_val]
          exact hs'.1)
    rw [hcard_u]
    have hsh := card_prefix_shifted_eq P.upper .north (fun t' ↦ (w.steps t').isUpOrHorizN)
      (embDW i) (by rw [hP_def, delestViennotOfMotz_upper_steps_zero])
      (fun t' ↦ by
        rw [hP_def, delestViennotOfMotz_upper_steps_succ]
        cases w.steps t' <;> simp)
    simpa [LabMotzkinStep.isUpOrHorizN_eq_true] using hsh
  · simp only [motzToBipartiteConfig_bot, dukesLeBorgneEquiv_symm_apply,
      dukesLeBorgneOfPolyomino_bot]
    by_cases hj : j.1 + 1 < n
    · rw [dite_eq_left hj]
      have hcast_n : (n - 1) + 1 = n := by omega
      have hcardN : (Finset.univ.filter fun s : Fin (m + 1 + n) ↦ P.lower.steps s = .north).card =
          (n - 1) + 1 := by rw [P.lower.card_north, hcast_n]
      have hj_val := orderEmb_snoc_eq P.lower .north hcardN embDN
        (fun k ↦ by
          rw [hP_def, delestViennotOfMotz_lower_steps_succ]
          have hk := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ w.card_down_or_horizN k)).2
          rcases hk with h | h
          · rw [h]
            rfl
          · rw [h]
            rfl)
        (by rw [hP_def, delestViennotOfMotz_lower_steps_last]) ⟨j.1, by omega⟩
      have hj_eq : (P.lower.northStepIndex j).1 = (embDN ⟨j.1, by omega⟩).1 + 1 := by
        let f : Fin n → Fin (m + 1 + n) := fun x ↦
          Finset.orderEmbOfFin
            (Finset.univ.filter fun s : Fin (m + 1 + n) ↦ P.lower.steps s = .north) hcardN
            (Fin.castOrderIso hcast_n.symm x)
        have hfn : f = ⇑P.lower.northStepIndex := by
          rw [NEPath.northStepIndex_def]
          exact Finset.orderEmbOfFin_unique P.lower.card_north
            (fun x ↦ Finset.orderEmbOfFin_mem _ hcardN (Fin.castOrderIso hcast_n.symm x))
            ((Finset.orderEmbOfFin _ hcardN).strictMono.comp
              (Fin.castOrderIso hcast_n.symm).strictMono)
        have hfj : f j = P.lower.northStepIndex j := congrFun hfn j
        have hcast_j : Fin.castOrderIso hcast_n.symm j =
            (⟨j.1, by omega⟩ : Fin (n - 1)).castSucc := Fin.ext rfl
        rw [← hfj]
        dsimp only [f]
        rw [hcast_j]
        exact hj_val
      have hcard_l : P.lower.northAbscissas j =
          (Finset.univ.filter fun s : Fin (m + 1 + n) ↦
            s.1 < (embDN ⟨j.1, by omega⟩).1 + 1 ∧ P.lower.steps s = .east).card := by
        have hcoord : (P.lower.coords (P.lower.northStepIndex j).castSucc).1 =
            P.lower.northAbscissas j := (P.lower.northAbscissas_def j).symm
        have hcast : (P.lower.northStepIndex j).castSucc =
            ⟨(embDN ⟨j.1, by omega⟩).1 + 1, by omega⟩ := Fin.ext hj_eq
        rw [hcast, P.lower.coords_fst_eq_card_eastHeights] at hcoord
        rw [← hcoord]
        refine Finset.card_bij (fun x _ ↦ P.lower.eastStepIndex x)
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by
              rw [P.lower.eastStepIndex_val]
              exact (Finset.mem_filter.mp hx).2,
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P.lower.card_east x)).2⟩⟩)
          (fun _ _ _ _ h ↦ P.lower.eastStepIndex.injective h) (fun s hs ↦ by
            have hs' := (Finset.mem_filter.mp hs).2
            have hmem : s ∈ Finset.map P.lower.eastStepIndex.toEmbedding Finset.univ := by
              rw [NEPath.eastStepIndex_def]
              simpa using hs'.2
            rcases Finset.mem_map.mp hmem with ⟨x, -, rfl⟩
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            rw [← P.lower.eastStepIndex_val]
            exact hs'.1)
      rw [hcard_l]
      have hsh := card_prefix_shifted_eq P.lower .east (fun t' ↦ (w.steps t').isUpOrHorizE)
        (embDN ⟨j.1, by omega⟩) (by rw [hP_def, delestViennotOfMotz_lower_steps_zero])
        (fun t' ↦ by
          rw [hP_def, delestViennotOfMotz_lower_steps_succ]
          cases w.steps t' <;> simp)
      simpa [LabMotzkinStep.isUpOrHorizE_eq_true] using hsh
    · rw [dite_eq_right hj]
      have hj_val : j.1 = n - 1 := by
        have hjlt : j.1 < n := j.2
        omega
      have hj_last : j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext hj_val
      rw [hj_last]
      exact (bot_last_eq_of_detSortedRec ((dukesLeBorgneEquiv m n).symm P)).symm

/-- Direct configuration bijection `motzToConfig w : DetSortedRec m n` from
`w : LabMotzkinPath m (n - 1)`. -/
def motzToConfig {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) : DetSortedRec m n :=
  let c := (dukesLeBorgneEquiv m n).symm ((delestViennotEquiv m n).symm w)
  have hst : IsBipartiteStable (motzToBipartiteConfig w) := by
    rw [motzToBipartiteConfig_eq_symm]
    exact c.1.2
  have hso : IsSorted (motzToBipartiteConfig w) := by
    rw [motzToBipartiteConfig_eq_symm]
    exact c.2.1
  have hdr : IsDetRecBipartite ⟨motzToBipartiteConfig w, hst⟩ := by
    have hceq : (⟨motzToBipartiteConfig w, hst⟩ : StableBipartiteConfig m n) = c.1 :=
      Subtype.ext (motzToBipartiteConfig_eq_symm w)
    rw [hceq]
    exact c.2.2
  DetSortedRec.mk (motzToBipartiteConfig w) hst hso hdr

@[simp, grind =] theorem motzToConfig_top {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) :
    (motzToConfig w).1.1.top = (motzToBipartiteConfig w).top := by rfl

@[simp, grind =] theorem motzToConfig_bot {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) :
    (motzToConfig w).1.1.bot = (motzToBipartiteConfig w).bot := by rfl

theorem motzToConfig_eq_symm {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) :
    motzToConfig w = (dukesLeBorgneEquiv m n).symm ((delestViennotEquiv m n).symm w) := by
  ext i
  · exact congrFun (congrArg BipartiteConfig.top (motzToBipartiteConfig_eq_symm w)) i
  · exact congrFun (congrArg BipartiteConfig.bot (motzToBipartiteConfig_eq_symm w)) i

/-- Single-pass state for the linear-time path-to-configuration scan: accumulated reversed
top and bottom lists together with running counters `tVal` and `bVal`. -/
structure MotzToDRState : Type where
  /-- Accumulated top charges in reverse order. -/
  topRev : List ℕ
  /-- Accumulated bottom charges in reverse order. -/
  botRev : List ℕ
  /-- Number of `{U, H^N}` steps seen so far. -/
  tVal : ℕ
  /-- Number of `{U, H^E}` steps seen so far. -/
  bVal : ℕ
  deriving DecidableEq, Repr

/-- Single step transition of the linear-time path-to-configuration scan on `s : LabMotzkinStep`. -/
def motzToDRStep (st : MotzToDRState) : LabMotzkinStep → MotzToDRState
  | .up => ⟨st.topRev, st.botRev, st.tVal + 1, st.bVal + 1⟩
  | .horizE => ⟨st.tVal :: st.topRev, st.botRev, st.tVal, st.bVal + 1⟩
  | .horizN => ⟨st.topRev, st.bVal :: st.botRev, st.tVal + 1, st.bVal⟩
  | .down => ⟨st.tVal :: st.topRev, st.bVal :: st.botRev, st.tVal, st.bVal⟩

/-- List output `(c^t, c^b)` of the single-pass linear-time scan on `steps : List LabMotzkinStep`
with final `m` appended to `c^b`. -/
def algoMotzToDRLists (m : ℕ) (steps : List LabMotzkinStep) : List ℕ × List ℕ :=
  let final := steps.foldl motzToDRStep ⟨[], [], 0, 0⟩
  (final.topRev.reverse, (m :: final.botRev).reverse)

theorem algoMotzToDRLists_def (m : ℕ) (steps : List LabMotzkinStep) :
    algoMotzToDRLists m steps =
      let final := steps.foldl motzToDRStep ⟨[], [], 0, 0⟩
      (final.topRev.reverse, (m :: final.botRev).reverse) := by rfl

/-- Generic recursive list-emit helper for `motzToTopList` / `motzToBotList`. -/
def motzToListGen (emit inc : LabMotzkinStep → Bool) (val : ℕ) :
    List LabMotzkinStep → List ℕ
  | [] => []
  | a :: tail =>
    let val' := if inc a then val + 1 else val
    let rest := motzToListGen emit inc val' tail
    if emit a then val :: rest else rest

/-- Direct recursive specification of the top-list output on `steps`. -/
def motzToTopList (tVal : ℕ) (steps : List LabMotzkinStep) : List ℕ :=
  motzToListGen LabMotzkinStep.isDownOrHorizE LabMotzkinStep.isUpOrHorizN tVal steps

/-- Direct recursive specification of the bottom-list output (before appending `m`) on `steps`. -/
def motzToBotList (bVal : ℕ) (steps : List LabMotzkinStep) : List ℕ :=
  motzToListGen LabMotzkinStep.isDownOrHorizN LabMotzkinStep.isUpOrHorizE bVal steps

private theorem foldl_motzToDRStep_eq (steps : List LabMotzkinStep) (init : MotzToDRState) :
    (steps.foldl motzToDRStep init).topRev.reverse =
      init.topRev.reverse ++ motzToTopList init.tVal steps ∧
    (steps.foldl motzToDRStep init).botRev.reverse =
      init.botRev.reverse ++ motzToBotList init.bVal steps := by
  induction steps generalizing init with
  | nil => simp [motzToTopList, motzToBotList, motzToListGen]
  | cons a tail ih =>
    rw [List.foldl_cons]
    obtain ⟨ht, hb⟩ := ih (motzToDRStep init a)
    rw [ht, hb]
    cases a <;> simp [motzToDRStep, motzToTopList, motzToBotList, motzToListGen, List.append_assoc]

private theorem motzToListGen_eq_map (emit inc : LabMotzkinStep → Bool)
    (hdisj : ∀ a, emit a = true → inc a = false) (val : ℕ) (steps : List LabMotzkinStep) :
    motzToListGen emit inc val steps =
      ((List.range steps.length).filter fun k ↦
          if h : k < steps.length then emit (steps[k]) else false).map
        fun k ↦ val + ((steps.take k).countP inc) := by
  induction steps generalizing val with
  | nil => simp [motzToListGen]
  | cons a tail ih =>
    have hrange : List.range (a :: tail).length = 0 :: (List.range tail.length).map Nat.succ := by
      rw [List.length_cons, List.range_succ_eq_map]
    rw [hrange, List.filter_cons]
    have h0 : (if h : 0 < (a :: tail).length then emit ((a :: tail)[0]) else false) = emit a := by
      simp
    rw [h0, List.filter_map]
    have hfilt : (List.range tail.length).filter ((fun k ↦
        if h : k < (a :: tail).length then emit ((a :: tail)[k]) else false) ∘ Nat.succ) =
        (List.range tail.length).filter (fun k ↦
          if h : k < tail.length then emit (tail[k]) else false) := by
      apply List.filter_congr
      intro k _
      by_cases hk : k < tail.length
      · have hsk : k + 1 < (a :: tail).length := Nat.succ_lt_succ hk
        change (if h : k + 1 < (a :: tail).length then emit ((a :: tail)[k + 1]) else false) = _
        rw [dite_eq_left hk, dite_eq_left hsk]
        rfl
      · have hsk : ¬ k + 1 < (a :: tail).length := by
          rw [List.length_cons]
          omega
        change (if h : k + 1 < (a :: tail).length then emit ((a :: tail)[k + 1]) else false) = _
        rw [dite_eq_right hk, dite_eq_right hsk]
    rw [hfilt]
    have hmap : (((List.range tail.length).filter fun k ↦
        if h : k < tail.length then emit (tail[k]) else false).map Nat.succ).map
          (fun k ↦ val + ((a :: tail).take k).countP inc) =
        ((List.range tail.length).filter fun k ↦
          if h : k < tail.length then emit (tail[k]) else false).map
          (fun k ↦ (if inc a then val + 1 else val) + (tail.take k).countP inc) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply, List.take_succ_cons, List.countP_cons]
      cases inc a
      · simp
      · simp
        omega
    simp only [motzToListGen]
    by_cases ha : emit a = true
    · have hinc : inc a = false := hdisj a ha
      simp only [ha, ↓reduceIte, List.map_cons, Nat.add_zero, List.take_zero, List.countP_nil,
        hinc, Bool.false_eq_true, ih] at *
      congr 1
      exact hmap.symm
    · have ha' : emit a = false := Bool.eq_false_iff.mpr ha
      simp only [ha', Bool.false_eq_true, ↓reduceIte, ih]
      exact hmap.symm

private theorem pairwise_lt_eq_of_mem_iff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => by
    have h := (hmem b).mpr (by simp)
    cases h
  | a :: _, [], _, _, hmem => by
    have h := (hmem a).mp (by simp)
    cases h
  | a :: l₁, b :: l₂, h1, h2, hmem => by
    have hab : a = b := by
      rcases lt_trichotomy a b with h | rfl | h
      · rcases List.mem_cons.mp ((hmem a).mp (by simp)) with rfl | ha'
        · exact False.elim (lt_irrefl _ h)
        · exact False.elim (lt_irrefl _ (lt_trans h (List.rel_of_pairwise_cons h2 ha')))
      · rfl
      · rcases List.mem_cons.mp ((hmem b).mpr (by simp)) with rfl | hb'
        · exact False.elim (lt_irrefl _ h)
        · exact False.elim (lt_irrefl _ (lt_trans h (List.rel_of_pairwise_cons h1 hb')))
    subst hab
    congr 1
    refine pairwise_lt_eq_of_mem_iff (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
      fun x ↦ ?_
    by_cases hxa : x = a
    · subst hxa
      exact ⟨fun hx ↦ False.elim (lt_irrefl _ (List.rel_of_pairwise_cons h1 hx)),
        fun hx ↦ False.elim (lt_irrefl _ (List.rel_of_pairwise_cons h2 hx))⟩
    · simpa [List.mem_cons, hxa] using hmem x

private theorem motzToListGen_ofFn_eq {L K : ℕ} (f : Fin L → LabMotzkinStep)
    (emit inc : LabMotzkinStep → Bool) (hdisj : ∀ a, emit a = true → inc a = false)
    (hcard : (Finset.univ.filter fun t : Fin L ↦ emit (f t) = true).card = K) :
    motzToListGen emit inc 0 (List.ofFn f) =
      List.ofFn (fun i : Fin K ↦
        (Finset.univ.filter fun t' : Fin L ↦
          t' < Finset.orderEmbOfFin (Finset.univ.filter fun t : Fin L ↦ emit (f t) = true)
            hcard i ∧ inc (f t') = true).card) := by
  let S := Finset.univ.filter fun t : Fin L ↦ emit (f t) = true
  let emb := Finset.orderEmbOfFin S hcard
  have h1 : ((List.range L).filter fun k ↦ if h : k < L then emit (f ⟨k, h⟩) else false).Pairwise
      (· < ·) := List.pairwise_lt_range.filter _
  have h2 : (List.ofFn fun i : Fin K ↦ (emb i).1).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ emb.strictMono hij
  have hfilt : (List.range L).filter (fun k ↦ if h : k < L then emit (f ⟨k, h⟩) else false) =
      List.ofFn (fun i : Fin K ↦ (emb i).1) := by
    refine pairwise_lt_eq_of_mem_iff h1 h2 fun k ↦ ?_
    simp only [List.mem_filter, List.mem_range, List.mem_ofFn]
    constructor
    · rintro ⟨hk, hpk⟩
      rw [dite_eq_left hk] at hpk
      have hcoe : (Finset.map emb.toEmbedding Finset.univ : Finset (Fin L)) = S := by
        ext t
        simp [emb]
      have hmem : (⟨k, hk⟩ : Fin L) ∈ Finset.map emb.toEmbedding Finset.univ := by
        rw [hcoe]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpk⟩
      rcases Finset.mem_map.mp hmem with ⟨i, -, hi⟩
      exact ⟨i, congrArg Fin.val hi⟩
    · rintro ⟨i, rfl⟩
      refine ⟨(emb i).2, ?_⟩
      rw [dite_eq_left (emb i).2]
      exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S hcard i)).2
  have hsub : (fun k ↦ if h : k < (List.ofFn f).length then emit ((List.ofFn f)[k]) else false) =
      (fun k ↦ if h : k < L then emit (f ⟨k, h⟩) else false) := by
    funext k
    by_cases hk : k < L
    · have hlen : k < (List.ofFn f).length := by simpa using hk
      rw [dite_eq_left hk, dite_eq_left hlen]
      simp
    · have hlen : ¬ k < (List.ofFn f).length := by simpa using hk
      rw [dite_eq_right hk, dite_eq_right hlen]
  rw [motzToListGen_eq_map emit inc hdisj, hsub, List.length_ofFn, hfilt, List.map_ofFn]
  simp_rw [zero_add]
  congr 1
  funext i
  have htake : (List.ofFn f).take (emb i).1 =
      List.ofFn (fun j : Fin (emb i).1 ↦ f ⟨j.1, lt_trans j.2 (emb i).2⟩) := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp
  change ((List.ofFn f).take (emb i).1).countP inc = _
  rw [htake, List.countP_ofFn]
  refine Finset.card_bij (fun j _ ↦ ⟨j.1, lt_trans j.2 (emb i).2⟩)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨j.2, (Finset.mem_filter.mp hj).2⟩⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun t' ht' ↦ by
      have ht'' := (Finset.mem_filter.mp ht').2
      exact ⟨⟨t'.1, ht''.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht''.2⟩, Fin.ext rfl⟩)

/-- The single-pass linear-time scan `algoMotzToDRLists` computes the exact top and bottom entry
lists of `motzToConfig w`. -/
theorem algoMotzToDRLists_eq_ofFn_motzToConfig {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) :
    (algoMotzToDRLists m (List.ofFn w.steps)).1 = List.ofFn (motzToConfig w).1.1.top ∧
    (algoMotzToDRLists m (List.ofFn w.steps)).2 = List.ofFn (motzToConfig w).1.1.bot := by
  refine ⟨?_, ?_⟩
  · have hfold := (foldl_motzToDRStep_eq (List.ofFn w.steps) ⟨[], [], 0, 0⟩).1
    simp only [algoMotzToDRLists, hfold, List.reverse_nil, List.nil_append, motzToTopList]
    have hcard : (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦
        (w.steps t).isDownOrHorizE = true).card = m := by
      simpa [LabMotzkinStep.isDownOrHorizE_eq_true] using w.card_down_or_horizE
    rw [motzToListGen_ofFn_eq w.steps _ _ (fun s ↦ by cases s <;> decide) hcard]
    congr 1
    funext i
    have hset : (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦
          (w.steps t).isDownOrHorizE = true) =
        (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦
          w.steps t = .down ∨ w.steps t = .horizE) := by
      ext t
      simp [LabMotzkinStep.isDownOrHorizE_eq_true]
    have hfn : ⇑(Finset.orderEmbOfFin _ hcard) = ⇑(Finset.orderEmbOfFin _ w.card_down_or_horizE) :=
      Finset.orderEmbOfFin_unique w.card_down_or_horizE
        (fun x ↦ hset ▸ Finset.orderEmbOfFin_mem _ hcard x)
        (Finset.orderEmbOfFin _ hcard).strictMono
    change _ = (motzToBipartiteConfig w).top i
    rw [motzToBipartiteConfig_top, congrFun hfn i]
    congr 1
    ext t'
    simp [LabMotzkinStep.isUpOrHorizN_eq_true]
  · have hn : 0 < n := NeZero.pos n
    have hfold := (foldl_motzToDRStep_eq (List.ofFn w.steps) ⟨[], [], 0, 0⟩).2
    simp only [algoMotzToDRLists, List.reverse_cons, hfold, List.reverse_nil, List.nil_append,
      motzToBotList]
    have hcard : (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦
        (w.steps t).isDownOrHorizN = true).card = n - 1 := by
      simpa [LabMotzkinStep.isDownOrHorizN_eq_true] using w.card_down_or_horizN
    rw [motzToListGen_ofFn_eq w.steps _ _ (fun s ↦ by cases s <;> decide) hcard]
    have hbot_ofFn : List.ofFn (motzToConfig w).1.1.bot =
        (List.ofFn fun j : Fin (n - 1) ↦ (motzToConfig w).1.1.bot ⟨j.1, by omega⟩) ++
          [(motzToConfig w).1.1.bot ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩] := by
      apply List.ext_getElem (by
        simp
        omega)
      intro k hk1 hk2
      by_cases hk : k < n - 1
      · simp only [List.getElem_ofFn, List.getElem_append_left, List.length_ofFn, hk]
      · have hkeq : k = n - 1 := by
          simp only [List.length_ofFn] at hk1
          omega
        subst hkeq
        simp only [List.getElem_ofFn, List.getElem_append_right, List.length_ofFn, le_refl,
          Nat.sub_self, List.getElem_singleton]
    rw [hbot_ofFn]
    congr 1
    · congr 1
      funext j
      have hset : (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦
            (w.steps t).isDownOrHorizN = true) =
          (Finset.univ.filter fun t : Fin (m + (n - 1)) ↦
            w.steps t = .down ∨ w.steps t = .horizN) := by
        ext t
        simp [LabMotzkinStep.isDownOrHorizN_eq_true]
      have hfn : ⇑(Finset.orderEmbOfFin _ hcard) =
          ⇑(Finset.orderEmbOfFin _ w.card_down_or_horizN) :=
        Finset.orderEmbOfFin_unique w.card_down_or_horizN
          (fun x ↦ hset ▸ Finset.orderEmbOfFin_mem _ hcard x)
          (Finset.orderEmbOfFin _ hcard).strictMono
      change _ = (motzToBipartiteConfig w).bot ⟨j.1, by omega⟩
      rw [motzToBipartiteConfig_bot, dite_eq_left (by
        simp
        omega), congrFun hfn j]
      congr 1
      ext t'
      simp [LabMotzkinStep.isUpOrHorizE_eq_true]
    · congr 1
      change m = (motzToBipartiteConfig w).bot ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      rw [motzToBipartiteConfig_bot, dite_eq_right (by
        simp
        omega)]

theorem algoMotzToDRLists_fst_length {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) :
    (algoMotzToDRLists m (List.ofFn w.steps)).1.length = m := by
  rw [(algoMotzToDRLists_eq_ofFn_motzToConfig w).1, List.length_ofFn]

theorem algoMotzToDRLists_snd_length {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) :
    (algoMotzToDRLists m (List.ofFn w.steps)).2.length = n := by
  rw [(algoMotzToDRLists_eq_ofFn_motzToConfig w).2, List.length_ofFn]

/-- Bipartite configuration constructed directly by indexing the top and bottom lists returned by
the single-pass linear-time scan `algoMotzToDRLists m (List.ofFn w.steps)`. -/
def algoMotzToDRBipartiteConfig {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) : BipartiteConfig m n where
  top i := (algoMotzToDRLists m (List.ofFn w.steps)).1[i.1]'(by
    rw [algoMotzToDRLists_fst_length]
    exact i.2)
  bot j := (algoMotzToDRLists m (List.ofFn w.steps)).2[j.1]'(by
    rw [algoMotzToDRLists_snd_length]
    exact j.2)

theorem algoMotzToDRBipartiteConfig_eq {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) :
    algoMotzToDRBipartiteConfig w = (motzToConfig w).1.1 := by
  obtain ⟨ht, hb⟩ := algoMotzToDRLists_eq_ofFn_motzToConfig w
  refine BipartiteConfig.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · dsimp [algoMotzToDRBipartiteConfig]
    simp [ht]
  · dsimp [algoMotzToDRBipartiteConfig]
    simp [hb]

/-- Bundled configuration `algoMotzToDR w : DetSortedRec m n` constructed directly from the output
lists of the single-pass linear-time scan `algoMotzToDRLists`. -/
def algoMotzToDR {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) : DetSortedRec m n :=
  let c := motzToConfig w
  have hst : IsBipartiteStable (algoMotzToDRBipartiteConfig w) := by
    rw [algoMotzToDRBipartiteConfig_eq]
    exact c.1.2
  have hso : IsSorted (algoMotzToDRBipartiteConfig w) := by
    rw [algoMotzToDRBipartiteConfig_eq]
    exact c.2.1
  have hdr : IsDetRecBipartite ⟨algoMotzToDRBipartiteConfig w, hst⟩ := by
    have hceq : (⟨algoMotzToDRBipartiteConfig w, hst⟩ : StableBipartiteConfig m n) = c.1 :=
      Subtype.ext (algoMotzToDRBipartiteConfig_eq w)
    rw [hceq]
    exact c.2.2
  DetSortedRec.mk (algoMotzToDRBipartiteConfig w) hst hso hdr

@[simp, grind =] theorem algoMotzToDR_top {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) (i : Fin m) :
    (algoMotzToDR w).1.1.top i =
      (algoMotzToDRLists m (List.ofFn w.steps)).1[i.1]'(by
        rw [algoMotzToDRLists_fst_length]
        exact i.2) := by rfl

@[simp, grind =] theorem algoMotzToDR_bot {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) (j : Fin n) :
    (algoMotzToDR w).1.1.bot j =
      (algoMotzToDRLists m (List.ofFn w.steps)).2[j.1]'(by
        rw [algoMotzToDRLists_snd_length]
        exact j.2) := by rfl

theorem algoMotzToDR_eq_motzToConfig {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) :
    algoMotzToDR w = motzToConfig w := by
  ext i
  · exact congrFun (congrArg BipartiteConfig.top (algoMotzToDRBipartiteConfig_eq w)) i
  · exact congrFun (congrArg BipartiteConfig.bot (algoMotzToDRBipartiteConfig_eq w)) i

/-- The single-pass linear-time map `algoMotzToDR` agrees with $\Phi^{-1} \circ \Xi^{-1}$
and with the direct `motzToConfig` construction, and its single-pass list loop `algoMotzToDRLists`
computes the exact top and bottom entries `c^t` and `c^b`. -/
theorem algoMotzToDR_eq_symm {m n : ℕ} [NeZero n] (w : LabMotzkinPath m (n - 1)) :
    algoMotzToDR w = (dukesLeBorgneEquiv m n).symm ((delestViennotEquiv m n).symm w) ∧
    (algoMotzToDR w = motzToConfig w) ∧
    (algoMotzToDRLists m (List.ofFn w.steps)).1 = List.ofFn (algoMotzToDR w).1.1.top ∧
    (algoMotzToDRLists m (List.ofFn w.steps)).2 = List.ofFn (algoMotzToDR w).1.1.bot := by
  have heq := algoMotzToDR_eq_motzToConfig w
  obtain ⟨ht, hb⟩ := algoMotzToDRLists_eq_ofFn_motzToConfig w
  exact ⟨heq.trans (motzToConfig_eq_symm w), heq, heq ▸ ht, heq ▸ hb⟩

/-- Concrete verification on $w = U U D H^E D U H^N H^E D \in \mathrm{LabMotz}_{5, 4}$:
`algoMotzToDR` produces $c = (2, 2, 2, 4, 4; 2, 3, 4, 5, 5)$ on $K_{5, 5}^0$, matching
`exaParaMotzPolyomino` under the Dukes–Le Borgne bijection. -/
theorem exaMotzToDR_properties :
    (algoMotzToDR (n := 5) exaParaMotzPath).1.1.top = ![2, 2, 2, 4, 4] ∧
    (algoMotzToDR (n := 5) exaParaMotzPath).1.1.bot = ![2, 3, 4, 5, 5] ∧
    algoMotzToDRLists 5 (List.ofFn exaParaMotzPath.steps) =
      ([2, 2, 2, 4, 4], [2, 3, 4, 5, 5]) ∧
    dukesLeBorgneEquiv 5 5 (algoMotzToDR (n := 5) exaParaMotzPath) = exaParaMotzPolyomino := by
  have hlists : algoMotzToDRLists 5 (List.ofFn exaParaMotzPath.steps) =
      ([2, 2, 2, 4, 4], [2, 3, 4, 5, 5]) := by
    rw [exaParaMotzPath_steps]
    decide
  obtain ⟨hsym, -, htop_l, hbot_l⟩ := algoMotzToDR_eq_symm (n := 5) exaParaMotzPath
  have htop : (algoMotzToDR (n := 5) exaParaMotzPath).1.1.top = ![2, 2, 2, 4, 4] := by
    apply List.ofFn_inj.mp
    rw [← htop_l, hlists]
    decide
  have hbot : (algoMotzToDR (n := 5) exaParaMotzPath).1.1.bot = ![2, 3, 4, 5, 5] := by
    apply List.ofFn_inj.mp
    rw [← hbot_l, hlists]
    decide
  have hpoly : dukesLeBorgneEquiv 5 5 (algoMotzToDR (n := 5) exaParaMotzPath) =
      exaParaMotzPolyomino := by
    rw [hsym, Equiv.apply_symm_apply]
    exact (Equiv.symm_apply_eq (delestViennotEquiv 5 5)).mpr exaParaMotz_properties.1.symm
  exact ⟨htop, hbot, hlists, hpoly⟩

end MotzToConfig

/-! ### 2. Stack-based inverse algorithm `DetSortedRec_{m, n} → LabMotz_{m, n - 1}` -/

section DRToMotz

/-- Initial top stack $c^t = (c^t_1, \dots, c^t_m, c^t_{m + 1} = n - 1)$ for a bipartite
configuration `c : BipartiteConfig m n`. -/
def initTopStack {m : ℕ} (n : ℕ) (c : BipartiteConfig m n) : List ℕ :=
  List.ofFn c.top ++ [n - 1]

theorem initTopStack_def {m : ℕ} (n : ℕ) (c : BipartiteConfig m n) :
    initTopStack n c = List.ofFn c.top ++ [n - 1] := by rfl

/-- Initial bottom stack $c^b = (c^b_1, \dots, c^b_n)$ for a bipartite configuration
`c : BipartiteConfig m n`. -/
def initBotStack {m n : ℕ} (c : BipartiteConfig m n) : List ℕ :=
  List.ofFn c.bot

theorem initBotStack_def {m n : ℕ} (c : BipartiteConfig m n) :
    initBotStack c = List.ofFn c.bot := by rfl

/-- Stack-based loop transforming a pair of non-negative integer stacks `(ts, bs)` into a word
over `LabMotzkinStep`:
- while both heads are positive, emit `U` and decrement all entries of both stacks by `1`;
- if `0 = ts.head < bs.head`, pop `ts`, emit `H^E`, and decrement `bs` by `1`;
- if `0 = bs.head < ts.head`, pop `bs`, emit `H^N`, and decrement `ts` by `1`;
- if both heads equal `0`, pop both stacks and emit `D`. -/
def algoDRToMotzLoop : List ℕ → List ℕ → List LabMotzkinStep
  | [], _ => []
  | _ :: _, [] => []
  | t :: ts, b :: bs =>
    if 0 < t ∧ 0 < b then
      .up :: algoDRToMotzLoop ((t :: ts).map (· - 1)) ((b :: bs).map (· - 1))
    else if t = 0 ∧ 0 < b then
      .horizE :: algoDRToMotzLoop ts ((b :: bs).map (· - 1))
    else if b = 0 ∧ 0 < t then
      .horizN :: algoDRToMotzLoop ((t :: ts).map (· - 1)) bs
    else
      .down :: algoDRToMotzLoop ts bs
termination_by ts bs => (ts.length + bs.length, ts.headD 0 + bs.headD 0)
decreasing_by
  all_goals
    simp_wf
    first
    | exact Prod.Lex.right _ (by omega)
    | exact Prod.Lex.left _ _ (by omega)

@[simp, grind =] theorem algoDRToMotzLoop_nil_left (bs : List ℕ) :
    algoDRToMotzLoop [] bs = [] := by
  unfold algoDRToMotzLoop
  rfl

@[simp, grind =] theorem algoDRToMotzLoop_nil_right (ts : List ℕ) :
    algoDRToMotzLoop ts [] = [] := by
  cases ts
  · unfold algoDRToMotzLoop
    rfl
  · unfold algoDRToMotzLoop
    rfl

/-- One step of the inner `while` loop when both stack heads are positive. -/
theorem algoDRToMotzLoop_up {t b : ℕ} (ts bs : List ℕ) (ht : 0 < t) (hb : 0 < b) :
    algoDRToMotzLoop (t :: ts) (b :: bs) =
      .up :: algoDRToMotzLoop ((t :: ts).map (· - 1)) ((b :: bs).map (· - 1)) := by
  rw [algoDRToMotzLoop]
  simp [ht, hb]

/-- First outer branch (`0 = c^t.head < c^b.head`): pop `c^t`, emit `H^E`, and decrement `c^b`. -/
@[simp, grind =] theorem algoDRToMotzLoop_horizE {b : ℕ} (ts bs : List ℕ) (hb : 0 < b) :
    algoDRToMotzLoop (0 :: ts) (b :: bs) =
      .horizE :: algoDRToMotzLoop ts ((b :: bs).map (· - 1)) := by
  rw [algoDRToMotzLoop]
  simp [hb]

/-- Second outer branch (`0 = c^b.head < c^t.head`): pop `c^b`, emit `H^N`, and decrement `c^t`. -/
@[simp, grind =] theorem algoDRToMotzLoop_horizN {t : ℕ} (ts bs : List ℕ) (ht : 0 < t) :
    algoDRToMotzLoop (t :: ts) (0 :: bs) =
      .horizN :: algoDRToMotzLoop ((t :: ts).map (· - 1)) bs := by
  rw [algoDRToMotzLoop]
  simp [ht]

/-- Final outer branch (`c^t.head = c^b.head = 0`): pop both stacks and emit `D`. -/
@[simp, grind =] theorem algoDRToMotzLoop_down (ts bs : List ℕ) :
    algoDRToMotzLoop (0 :: ts) (0 :: bs) = .down :: algoDRToMotzLoop ts bs := by
  rw [algoDRToMotzLoop]
  simp

/-- Full inner `while`-loop reduction: for `k ≤ min t b`, `algoDRToMotzLoop (t :: ts) (b :: bs)`
emits `k` copies of `.up` and subtracts `k` from every entry of both stacks. -/
theorem algoDRToMotzLoop_replicate_up :
    ∀ (k t b : ℕ) (ts bs : List ℕ), k ≤ min t b →
      algoDRToMotzLoop (t :: ts) (b :: bs) =
        List.replicate k .up ++
          algoDRToMotzLoop ((t :: ts).map (· - k)) ((b :: bs).map (· - k))
  | 0, t, b, ts, bs, _ => by simp
  | k + 1, t, b, ts, bs, hk => by
    have ht : 0 < t := by omega
    have hb : 0 < b := by omega
    rw [algoDRToMotzLoop_up ts bs ht hb, List.map_cons, List.map_cons]
    have ih := algoDRToMotzLoop_replicate_up k (t - 1) (b - 1) (ts.map (· - 1)) (bs.map (· - 1))
      (by omega)
    rw [ih, List.replicate_succ, List.cons_append]
    have hmap_sub (x : ℕ) (xs : List ℕ) :
        ((x - 1) :: xs.map (· - 1)).map (· - k) = (x :: xs).map (· - (k + 1)) := by
      simp only [List.map_cons, List.map_map]
      congr 1
      · omega
      · apply List.map_congr_left
        intro y _
        dsimp
        omega
    rw [hmap_sub t ts, hmap_sub b bs]

/-- Case 1 reduction (`t < b`): `algoDRToMotzLoop` emits `t` copies of `U`, then `H^E`, and
continues on `ts.map (· - t)` and `(b :: bs).map (· - (t + 1))`. -/
theorem algoDRToMotzLoop_case_lt_top {t b : ℕ} (ts bs : List ℕ) (hlt : t < b) :
    algoDRToMotzLoop (t :: ts) (b :: bs) =
      List.replicate t .up ++ .horizE ::
        algoDRToMotzLoop (ts.map (· - t)) ((b :: bs).map (· - (t + 1))) := by
  rw [algoDRToMotzLoop_replicate_up t t b ts bs (by omega)]
  simp only [List.map_cons, Nat.sub_self]
  rw [algoDRToMotzLoop_horizE _ _ (by omega)]
  simp only [List.map_cons, List.map_map]
  rfl

/-- Case 2 reduction (`b < t`): `algoDRToMotzLoop` emits `b` copies of `U`, then `H^N`, and
continues on `(t :: ts).map (· - (b + 1))` and `bs.map (· - b)`. -/
theorem algoDRToMotzLoop_case_lt_bot {t b : ℕ} (ts bs : List ℕ) (hlt : b < t) :
    algoDRToMotzLoop (t :: ts) (b :: bs) =
      List.replicate b .up ++ .horizN ::
        algoDRToMotzLoop ((t :: ts).map (· - (b + 1))) (bs.map (· - b)) := by
  rw [algoDRToMotzLoop_replicate_up b t b ts bs (by omega)]
  simp only [List.map_cons, Nat.sub_self]
  rw [algoDRToMotzLoop_horizN _ _ (by omega)]
  simp only [List.map_cons, List.map_map]
  rfl

/-- Case 3 reduction (`t = b`): `algoDRToMotzLoop` emits `t` copies of `U`, then `D`, and
continues on `ts.map (· - t)` and `bs.map (· - t)`. -/
theorem algoDRToMotzLoop_case_eq (t : ℕ) (ts bs : List ℕ) :
    algoDRToMotzLoop (t :: ts) (t :: bs) =
      List.replicate t .up ++ .down ::
        algoDRToMotzLoop (ts.map (· - t)) (bs.map (· - t)) := by
  rw [algoDRToMotzLoop_replicate_up t t t ts bs (by omega)]
  simp only [List.map_cons, Nat.sub_self, algoDRToMotzLoop_down]

/-- In any `c : DetSortedRec m n` with `m ≥ 1`, if the minimum top entry equals the minimum bottom
entry (`c^t_1 = c^b_1`), then their common value `k` satisfies `1 ≤ k`. -/
theorem detSortedRec_pos_of_top_zero_eq_bot_zero {m n : ℕ} [NeZero n] (hm : 0 < m)
    (c : DetSortedRec m n) (heq : c.1.1.top ⟨0, hm⟩ = c.1.1.bot ⟨0, NeZero.pos n⟩) :
    0 < c.1.1.top ⟨0, hm⟩ := by
  have hn : 0 < n := NeZero.pos n
  by_contra hle
  have ht0 : c.1.1.top ⟨0, hm⟩ = 0 := by omega
  have hb0 : c.1.1.bot ⟨0, hn⟩ = 0 := by omega
  have hrec := (isDetRecBipartite_iff_forall_thresholdCount_le_of_isSorted c.isSorted).mp c.2.2
    ⟨0, hn⟩
  rw [hb0, thresholdCount_apply] at hrec
  dsimp only at hrec
  have hmem : (⟨0, hm⟩ : Fin m) ∈ Finset.univ.filter (fun i : Fin m ↦ c.1.1.top i < 0 + 1) := by
    simp [ht0]
  have hpos : 0 < (Finset.univ.filter fun i : Fin m ↦ c.1.1.top i < 0 + 1).card :=
    Finset.card_pos.mpr ⟨⟨0, hm⟩, hmem⟩
  omega

/-- Raw word output of the stack-based algorithm before deleting the final `D`-step. -/
def algoDRToMotzRaw {m n : ℕ} (c : BipartiteConfig m n) : List LabMotzkinStep :=
  algoDRToMotzLoop (initTopStack n c) (initBotStack c)

theorem algoDRToMotzRaw_def {m n : ℕ} (c : BipartiteConfig m n) :
    algoDRToMotzRaw c = algoDRToMotzLoop (initTopStack n c) (initBotStack c) := by rfl

/-- Word output of the stack-based algorithm after deleting the final `D`-step. -/
def algoDRToMotzWord {m n : ℕ} (c : BipartiteConfig m n) : List LabMotzkinStep :=
  (algoDRToMotzRaw c).dropLast

theorem algoDRToMotzWord_def {m n : ℕ} (c : BipartiteConfig m n) :
    algoDRToMotzWord c = (algoDRToMotzRaw c).dropLast := by rfl

private theorem motzToListGen_add (emit inc : LabMotzkinStep → Bool) (val d : ℕ)
    (steps : List LabMotzkinStep) :
    motzToListGen emit inc (val + d) steps =
      (motzToListGen emit inc val steps).map (· + d) := by
  induction steps generalizing val with
  | nil => rfl
  | cons a tail ih =>
    simp only [motzToListGen]
    have hval : (if inc a then val + d + 1 else val + d) =
        (if inc a then val + 1 else val) + d := by
      cases inc a <;> simp [Nat.add_right_comm]
    rw [hval, ih]
    cases emit a <;> simp

private theorem motzToListGen_append (emit inc : LabMotzkinStep → Bool) (val : ℕ)
    (u₁ u₂ : List LabMotzkinStep) :
    motzToListGen emit inc val (u₁ ++ u₂) =
      motzToListGen emit inc val u₁ ++
        motzToListGen emit inc (val + u₁.countP inc) u₂ := by
  induction u₁ generalizing val with
  | nil => simp [motzToListGen]
  | cons a tail ih =>
    simp only [List.cons_append, motzToListGen, List.countP_cons]
    rw [ih]
    have hcnt : (if inc a then val + 1 else val) + tail.countP inc =
        val + (tail.countP inc + if inc a then 1 else 0) := by
      cases inc a
      · simp
      · simp
        omega
    rw [hcnt]
    cases emit a <;> simp [List.cons_append]

private theorem map_add_one_sub_one (l : List ℕ) :
    (l.map (· + 1)).map (· - 1) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem motzToTopList_one (u : List LabMotzkinStep) :
    motzToTopList 1 u = (motzToTopList 0 u).map (· + 1) :=
  motzToListGen_add LabMotzkinStep.isDownOrHorizE LabMotzkinStep.isUpOrHorizN 0 1 u

private theorem motzToBotList_one (u : List LabMotzkinStep) :
    motzToBotList 1 u = (motzToBotList 0 u).map (· + 1) :=
  motzToListGen_add LabMotzkinStep.isDownOrHorizN LabMotzkinStep.isUpOrHorizE 0 1 u

private theorem motzToTopList_snoc_down (ws : List LabMotzkinStep) :
    motzToTopList 0 (ws ++ [.down]) =
      motzToTopList 0 ws ++ [ws.countP LabMotzkinStep.isUpOrHorizN] := by
  simp [motzToTopList, motzToListGen_append, motzToListGen]

private theorem motzToBotList_snoc_down (ws : List LabMotzkinStep) :
    motzToBotList 0 (ws ++ [.down]) =
      motzToBotList 0 ws ++ [ws.countP LabMotzkinStep.isUpOrHorizE] := by
  simp [motzToBotList, motzToListGen_append, motzToListGen]

private theorem motzToTopList_snoc_down_ne_nil (ws : List LabMotzkinStep) :
    motzToTopList 0 (ws ++ [.down]) ≠ [] := by
  rw [motzToTopList_snoc_down]
  simp

private theorem motzToBotList_snoc_down_ne_nil (ws : List LabMotzkinStep) :
    motzToBotList 0 (ws ++ [.down]) ≠ [] := by
  rw [motzToBotList_snoc_down]
  simp

/-- Exact stack-inversion identity: for every word `ws : List LabMotzkinStep`, running
`algoDRToMotzLoop` on the top and bottom charge lists of `ws ++ [.down]` recovers
`ws ++ [.down]`. -/
private theorem algoDRToMotzLoop_motzToList_snoc_down (ws : List LabMotzkinStep) :
    algoDRToMotzLoop (motzToTopList 0 (ws ++ [.down])) (motzToBotList 0 (ws ++ [.down])) =
      ws ++ [.down] := by
  induction ws with
  | nil =>
    simp [motzToTopList, motzToBotList, motzToListGen]
  | cons s ws' ih =>
    obtain ⟨t₀, ts₀, ht₀⟩ := List.exists_cons_of_ne_nil (motzToTopList_snoc_down_ne_nil ws')
    obtain ⟨b₀, bs₀, hb₀⟩ := List.exists_cons_of_ne_nil (motzToBotList_snoc_down_ne_nil ws')
    have ht1 : motzToTopList 1 (ws' ++ [.down]) = (t₀ + 1) :: ts₀.map (· + 1) := by
      rw [motzToTopList_one, ht₀, List.map_cons]
    have hb1 : motzToBotList 1 (ws' ++ [.down]) = (b₀ + 1) :: bs₀.map (· + 1) := by
      rw [motzToBotList_one, hb₀, List.map_cons]
    rw [List.cons_append]
    cases s with
    | up =>
      have htop : motzToTopList 0 (.up :: (ws' ++ [.down])) = (t₀ + 1) :: ts₀.map (· + 1) := by
        simpa [motzToTopList, motzToListGen] using ht1
      have hbot : motzToBotList 0 (.up :: (ws' ++ [.down])) = (b₀ + 1) :: bs₀.map (· + 1) := by
        simpa [motzToBotList, motzToListGen] using hb1
      rw [htop, hbot, algoDRToMotzLoop_up _ _ (Nat.succ_pos _) (Nat.succ_pos _)]
      simp only [List.map_cons, Nat.succ_sub_one, map_add_one_sub_one]
      rw [← ht₀, ← hb₀, ih]
    | horizE =>
      have htop : motzToTopList 0 (.horizE :: (ws' ++ [.down])) = 0 :: t₀ :: ts₀ := by
        change 0 :: motzToTopList 0 (ws' ++ [.down]) = 0 :: t₀ :: ts₀
        rw [ht₀]
      have hbot : motzToBotList 0 (.horizE :: (ws' ++ [.down])) = (b₀ + 1) :: bs₀.map (· + 1) := by
        simpa [motzToBotList, motzToListGen] using hb1
      rw [htop, hbot, algoDRToMotzLoop_horizE _ _ (Nat.succ_pos _)]
      simp only [List.map_cons, Nat.succ_sub_one, map_add_one_sub_one]
      rw [← ht₀, ← hb₀, ih]
    | horizN =>
      have htop : motzToTopList 0 (.horizN :: (ws' ++ [.down])) = (t₀ + 1) :: ts₀.map (· + 1) := by
        simpa [motzToTopList, motzToListGen] using ht1
      have hbot : motzToBotList 0 (.horizN :: (ws' ++ [.down])) = 0 :: b₀ :: bs₀ := by
        change 0 :: motzToBotList 0 (ws' ++ [.down]) = 0 :: b₀ :: bs₀
        rw [hb₀]
      rw [htop, hbot, algoDRToMotzLoop_horizN _ _ (Nat.succ_pos _)]
      simp only [List.map_cons, Nat.succ_sub_one, map_add_one_sub_one]
      rw [← ht₀, ← hb₀, ih]
    | down =>
      have htop : motzToTopList 0 (.down :: (ws' ++ [.down])) = 0 :: t₀ :: ts₀ := by
        change 0 :: motzToTopList 0 (ws' ++ [.down]) = 0 :: t₀ :: ts₀
        rw [ht₀]
      have hbot : motzToBotList 0 (.down :: (ws' ++ [.down])) = 0 :: b₀ :: bs₀ := by
        change 0 :: motzToBotList 0 (ws' ++ [.down]) = 0 :: b₀ :: bs₀
        rw [hb₀]
      rw [htop, hbot, algoDRToMotzLoop_down, ← ht₀, ← hb₀, ih]

private theorem initStacks_motzToConfig_eq {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) :
    initTopStack n (algoMotzToDR w).1.1 = motzToTopList 0 (List.ofFn w.steps ++ [.down]) ∧
    initBotStack (algoMotzToDR w).1.1 = motzToBotList 0 (List.ofFn w.steps ++ [.down]) := by
  obtain ⟨-, -, htop_l, hbot_l⟩ := algoMotzToDR_eq_symm (n := n) w
  obtain ⟨hfold_t, hfold_b⟩ := foldl_motzToDRStep_eq (List.ofFn w.steps) ⟨[], [], 0, 0⟩
  simp only [algoMotzToDRLists, hfold_t, hfold_b, List.reverse_cons, List.reverse_nil,
    List.nil_append] at htop_l hbot_l
  have hcnt_t : (List.ofFn w.steps).countP LabMotzkinStep.isUpOrHorizN = n - 1 := by
    rw [List.countP_ofFn]
    simpa [LabMotzkinStep.isUpOrHorizN_eq_true] using w.card_up_or_horizN
  have hcnt_b : (List.ofFn w.steps).countP LabMotzkinStep.isUpOrHorizE = m := by
    rw [List.countP_ofFn]
    simpa [LabMotzkinStep.isUpOrHorizE_eq_true] using w.card_up_or_horizE
  refine ⟨?_, ?_⟩
  · rw [initTopStack_def, ← htop_l, motzToTopList_snoc_down, hcnt_t]
  · rw [initBotStack_def, ← hbot_l, motzToBotList_snoc_down, hcnt_b]

/-- Before deleting the final `D`-step, `algoDRToMotzRaw c.1.1` outputs the step sequence of
`delestViennotEquiv m n (dukesLeBorgneEquiv m n c)` followed by `[.down]`. -/
theorem algoDRToMotzRaw_eq_ofFn_append_down {m n : ℕ} [NeZero n] (c : DetSortedRec m n) :
    algoDRToMotzRaw c.1.1 =
      List.ofFn (delestViennotEquiv m n (dukesLeBorgneEquiv m n c)).steps ++ [.down] := by
  let w := delestViennotEquiv m n (dukesLeBorgneEquiv m n c)
  have hc : algoMotzToDR (n := n) w = c := by
    rw [(algoMotzToDR_eq_symm (n := n) w).1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  obtain ⟨ht, hb⟩ := initStacks_motzToConfig_eq (n := n) w
  rw [hc] at ht hb
  rw [algoDRToMotzRaw_def, ht, hb]
  exact algoDRToMotzLoop_motzToList_snoc_down (List.ofFn w.steps)

/-- After deleting the final `D`-step, `algoDRToMotzWord c.1.1` equals the step word of
`delestViennotEquiv m n (dukesLeBorgneEquiv m n c)`. -/
theorem algoDRToMotzWord_eq_ofFn {m n : ℕ} [NeZero n] (c : DetSortedRec m n) :
    algoDRToMotzWord c.1.1 =
      List.ofFn (delestViennotEquiv m n (dukesLeBorgneEquiv m n c)).steps := by
  rw [algoDRToMotzWord_def, algoDRToMotzRaw_eq_ofFn_append_down, List.dropLast_concat]

/-- Base case `m = 0, n = 1`: on the unique recurrent configuration `c : DetSortedRec 0 1`,
`algoDRToMotzRaw c.1.1 = [.down]` and `algoDRToMotzWord c.1.1 = []`. -/
theorem algoDRToMotz_base_zero_one (c : DetSortedRec 0 1) :
    initTopStack 1 c.1.1 = [0] ∧
    initBotStack c.1.1 = [0] ∧
    algoDRToMotzRaw c.1.1 = [.down] ∧
    algoDRToMotzWord c.1.1 = [] := by
  have hbot0 : c.1.1.bot 0 = 0 := bot_last_eq_of_detSortedRec c
  have htop : initTopStack 1 c.1.1 = [0] := by simp [initTopStack_def]
  have hbot : initBotStack c.1.1 = [0] := by
    rw [initBotStack_def, List.ofFn_succ, List.ofFn_zero, hbot0]
  have hraw : algoDRToMotzRaw c.1.1 = [.down] := by
    rw [algoDRToMotzRaw_def, htop, hbot, algoDRToMotzLoop_down, algoDRToMotzLoop_nil_left]
  have hword : algoDRToMotzWord c.1.1 = [] := by
    rw [algoDRToMotzWord_def, hraw]
    rfl
  exact ⟨htop, hbot, hraw, hword⟩

theorem algoDRToMotzWord_length {m n : ℕ} [NeZero n] (c : DetSortedRec m n) :
    (algoDRToMotzWord c.1.1).length = m + (n - 1) := by
  rw [algoDRToMotzWord_eq_ofFn, List.length_ofFn]

/-- Indexed step function extracted directly from `algoDRToMotzWord c.1.1`. -/
def algoDRToMotzSteps {m n : ℕ} [NeZero n] (c : DetSortedRec m n)
    (t : Fin (m + (n - 1))) : LabMotzkinStep :=
  (algoDRToMotzWord c.1.1)[t.1]'(by
    rw [algoDRToMotzWord_length]
    exact t.2)

theorem algoDRToMotzSteps_eq {m n : ℕ} [NeZero n] (c : DetSortedRec m n)
    (t : Fin (m + (n - 1))) :
    algoDRToMotzSteps c t =
      (delestViennotEquiv m n (dukesLeBorgneEquiv m n c)).steps t := by
  dsimp only [algoDRToMotzSteps]
  simp only [algoDRToMotzWord_eq_ofFn, List.getElem_ofFn]

/-- Labelled Motzkin path `algoDRToMotz c : LabMotzkinPath m (n - 1)` constructed directly from
the output word `algoDRToMotzWord c.1.1` of the stack-based algorithm. -/
def algoDRToMotz {m n : ℕ} [NeZero n] (c : DetSortedRec m n) : LabMotzkinPath m (n - 1) :=
  let w₀ := delestViennotEquiv m n (dukesLeBorgneEquiv m n c)
  have hsteps : algoDRToMotzSteps c = w₀.steps := funext (algoDRToMotzSteps_eq c)
  LabMotzkinPath.ofStepsAndHeight
    (algoDRToMotzSteps c)
    w₀.base.height
    (Combinatorics.MotzkinPath.height_zero w₀.base)
    (Combinatorics.MotzkinPath.height_last w₀.base)
    (fun t ↦ by
      rw [hsteps, w₀.steps_toMotzkinStep]
      exact w₀.base.nextHeight?_height_castSucc t)
    (by
      rw [hsteps]
      exact w₀.card_up_or_horizE)

@[simp, grind =] theorem algoDRToMotz_steps {m n : ℕ} [NeZero n] (c : DetSortedRec m n) :
    (algoDRToMotz c).steps = algoDRToMotzSteps c := by rfl

/-- The stack-based map `algoDRToMotz` agrees with the composite bijection
$\Xi \circ \Phi : \mathrm{DetSortedRec}_{m, n} \to \mathrm{LabMotz}_{m, n - 1}$. -/
theorem algoDRToMotz_eq_comp {m n : ℕ} [NeZero n] (c : DetSortedRec m n) :
    algoDRToMotz c = delestViennotEquiv m n (dukesLeBorgneEquiv m n c) :=
  LabMotzkinPath.ext (funext (algoDRToMotzSteps_eq c))

/-- Before deleting the final step, `algoDRToMotzRaw c.1.1` equals the step word of
`algoDRToMotz c` followed by a terminal `.down` step. -/
theorem algoDRToMotzRaw_eq_snoc {m n : ℕ} [NeZero n] (c : DetSortedRec m n) :
    algoDRToMotzRaw c.1.1 = List.ofFn (algoDRToMotz c).steps ++ [.down] := by
  rw [algoDRToMotz_eq_comp, algoDRToMotzRaw_eq_ofFn_append_down]

/-- Bundled algorithmic equivalence `DetSortedRec m n ≃ LabMotzkinPath m (n - 1)` pairing
`algoDRToMotz` with `algoMotzToDR`. -/
def algoDRToMotzEquiv (m n : ℕ) [NeZero n] :
    DetSortedRec m n ≃ LabMotzkinPath m (n - 1) where
  toFun := algoDRToMotz
  invFun := algoMotzToDR
  left_inv c := by
    rw [algoDRToMotz_eq_comp, (algoMotzToDR_eq_symm _).1,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv w := by
    rw [(algoMotzToDR_eq_symm w).1, algoDRToMotz_eq_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]

@[simp, grind =] theorem algoDRToMotzEquiv_apply {m n : ℕ} [NeZero n] (c : DetSortedRec m n) :
    algoDRToMotzEquiv m n c = algoDRToMotz c := by rfl

@[simp, grind =] theorem algoDRToMotzEquiv_symm_apply {m n : ℕ} [NeZero n]
    (w : LabMotzkinPath m (n - 1)) :
    (algoDRToMotzEquiv m n).symm w = algoMotzToDR w := by rfl

/-- **Level-area identity** for the bijection `algoDRToMotz`: for every sorted deterministically
recurrent configuration $c \in \mathrm{DetSortedRec}_{m, n}$,
$\mathrm{level}(c) = \mathrm{Area}(w(c))$ (in both `ℤ` and `ℚ`). -/
theorem level_eq_area_algoDRToMotz {m n : ℕ} [NeZero n] (c : DetSortedRec m n) :
    level c.1.1 = ((algoDRToMotz c).intArea : ℤ) ∧
    (level c.1.1 : ℚ) = (algoDRToMotz c).area := by
  have hdlb := level_eq_area_dukesLeBorgneEquiv c
  have hdv := area_delestViennotEquiv_nat (dukesLeBorgneEquiv m n c)
  rw [← algoDRToMotz_eq_comp c] at hdv
  have hint : level c.1.1 = ((algoDRToMotz c).intArea : ℤ) := by
    rw [hdlb, hdv]
    push_cast
    ring
  refine ⟨hint, ?_⟩
  rw [hint, (algoDRToMotz c).area_eq_intArea]
  push_cast
  rfl

/-- Concrete sorted deterministically recurrent configuration $c = (2, 2, 2, 4, 4; 2, 3, 4, 5, 5)$
on $K_{5, 5}^0$. -/
def exaDRToMotzConfig : DetSortedRec 5 5 :=
  algoMotzToDR (n := 5) exaParaMotzPath

/-- Concrete verification of the stack-based algorithm on $c = (2, 2, 2, 4, 4; 2, 3, 4, 5, 5)$:
initial stacks `[2, 2, 2, 4, 4, 4]` and `[2, 3, 4, 5, 5]`, raw loop output
`U U D H^E D U H^N H^E D D`, truncated path `exaParaMotzPath = U U D H^E D U H^N H^E D`, and
configuration level `level c = 8 = Area(w(c))`. -/
theorem exaDRToMotz_properties :
    exaDRToMotzConfig.1.1.top = ![2, 2, 2, 4, 4] ∧
    exaDRToMotzConfig.1.1.bot = ![2, 3, 4, 5, 5] ∧
    initTopStack 5 exaDRToMotzConfig.1.1 = [2, 2, 2, 4, 4, 4] ∧
    initBotStack exaDRToMotzConfig.1.1 = [2, 3, 4, 5, 5] ∧
    algoDRToMotzRaw exaDRToMotzConfig.1.1 =
      [.up, .up, .down, .horizE, .down, .up, .horizN, .horizE, .down, .down] ∧
    algoDRToMotzWord exaDRToMotzConfig.1.1 =
      [.up, .up, .down, .horizE, .down, .up, .horizN, .horizE, .down] ∧
    algoDRToMotz exaDRToMotzConfig = exaParaMotzPath ∧
    level exaDRToMotzConfig.1.1 = 8 := by
  obtain ⟨htop, hbot, -, -⟩ := exaMotzToDR_properties
  change exaDRToMotzConfig.1.1.top = ![2, 2, 2, 4, 4] at htop
  change exaDRToMotzConfig.1.1.bot = ![2, 3, 4, 5, 5] at hbot
  have hitop : initTopStack 5 exaDRToMotzConfig.1.1 = [2, 2, 2, 4, 4, 4] := by
    rw [initTopStack_def, htop]
    decide
  have hibot : initBotStack exaDRToMotzConfig.1.1 = [2, 3, 4, 5, 5] := by
    rw [initBotStack_def, hbot]
    decide
  have hmotz : algoDRToMotz exaDRToMotzConfig = exaParaMotzPath :=
    (algoDRToMotzEquiv 5 5).right_inv exaParaMotzPath
  have hraw : algoDRToMotzRaw exaDRToMotzConfig.1.1 =
      [.up, .up, .down, .horizE, .down, .up, .horizN, .horizE, .down, .down] := by
    rw [algoDRToMotzRaw_eq_snoc, hmotz, exaParaMotzPath_steps]
    decide
  have hword : algoDRToMotzWord exaDRToMotzConfig.1.1 =
      [.up, .up, .down, .horizE, .down, .up, .horizN, .horizE, .down] := by
    rw [algoDRToMotzWord_def, hraw]
    decide
  have hlvl : level exaDRToMotzConfig.1.1 = 8 := by
    rw [(level_eq_area_algoDRToMotz exaDRToMotzConfig).1, hmotz,
      exaParaMotz_properties.2.2.1]
    rfl
  exact ⟨htop, hbot, hitop, hibot, hraw, hword, hmotz, hlvl⟩

end DRToMotz

end Papers.arxiv_2409_11811
