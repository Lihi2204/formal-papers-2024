module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16173.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Balinski Half-Integrality and Lemma 1

Formalizes the polyhedral half-integrality foundations needed across Section 3 of Gergely Csáji,
*Extending Stable and Popular Matching Algorithms from Bipartite to Arbitrary Instances*
(`arXiv:2409.16173`):

- **Bipartite matching polytope integrality** (`exists_convexComb_bipIntMatchings`): every
  fractional matching on a finite bipartite multigraph is a positive convex combination of
  integral matchings (proved from scratch by alternating-path / even-cycle perturbation).
- **Balinski's (1965) half-integrality theorem** (`exists_convexComb_halfMatchings`, cited at
  `main.tex:260, 357`): every fractional matching on a finite loopless multigraph is a positive
  convex combination of half-matchings.
- **Lemma 1** (`lemma1_exists_optimal_halfMatching_gammaStable`, `main.tex:353-355`): there
  always exists a half-integral optimal solution to `Max-γ-fSRTI` (and `Max-fSRTI`), plus
  existence of a critical half-matching whenever a critical fractional-matching exists
  (`exists_halfMatching_critical`, used in Theorem 4 Claim 1, `main.tex:612`).
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics

universe u v w

/-! ### Bipartite Multigraph Fractional-Matching Integrality -/

section BipartiteIntegrality

variable {L : Type u} {R : Type v} {A : Type w}

/-- Left vertex load in a bipartite multigraph `(L, R, A, src, dst)`. -/
noncomputable def bipLeftLoad [Fintype A] (src : A → L) (y : A → ℝ) (u : L) : ℝ := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a => src a = u), y a

/-- Right vertex load in a bipartite multigraph `(L, R, A, src, dst)`. -/
noncomputable def bipRightLoad [Fintype A] (dst : A → R) (y : A → ℝ) (v : R) : ℝ := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a => dst a = v), y a

private lemma bipLeftLoad_eq_sum_ite [Fintype A] (src : A → L) (y : A → ℝ) (u : L)
    [∀ a, Decidable (src a = u)] :
    bipLeftLoad src y u = ∑ a : A, if src a = u then y a else 0 := by
  classical
  rw [bipLeftLoad, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : src a = u <;> simp [h]

private lemma bipRightLoad_eq_sum_ite [Fintype A] (dst : A → R) (y : A → ℝ) (v : R)
    [∀ a, Decidable (dst a = v)] :
    bipRightLoad dst y v = ∑ a : A, if dst a = v then y a else 0 := by
  classical
  rw [bipRightLoad, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : dst a = v <;> simp [h]

/-- Fractional matching on a bipartite multigraph `(L, R, A, src, dst)`. -/
structure IsBipFracMatching [Fintype A] (src : A → L) (dst : A → R) (y : A → ℝ) : Prop where
  /-- Nonnegative arc weights. -/
  nonneg : ∀ a, 0 ≤ y a
  /-- Left vertex load is at most `1`. -/
  left_le : ∀ u : L, bipLeftLoad src y u ≤ 1
  /-- Right vertex load is at most `1`. -/
  right_le : ∀ v : R, bipRightLoad dst y v ≤ 1

/-- Integral matching on a bipartite multigraph `(L, R, A, src, dst)`. -/
structure IsBipIntMatching [Fintype A] (src : A → L) (dst : A → R) (y : A → ℝ) : Prop where
  /-- `y` is a bipartite fractional matching. -/
  toFrac : IsBipFracMatching src dst y
  /-- Every arc weight is `0` or `1`. -/
  zero_or_one : ∀ a, y a = 0 ∨ y a = 1

private def bipInc (src : A → L) (dst : A → R) (a : A) (x : L ⊕ R) : Prop :=
  match x with
  | Sum.inl u => src a = u
  | Sum.inr v => dst a = v

private def bipLink (src : A → L) (dst : A → R) (a : A) (x y : L ⊕ R) : Prop :=
  (x = Sum.inl (src a) ∧ y = Sum.inr (dst a)) ∨ (x = Sum.inr (dst a) ∧ y = Sum.inl (src a))

private lemma bipLink_symm {src : A → L} {dst : A → R} {a : A} {x y : L ⊕ R}
    (h : bipLink src dst a x y) : bipLink src dst a y x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

private lemma bipLink_inc_left {src : A → L} {dst : A → R} {a : A} {x y : L ⊕ R}
    (h : bipLink src dst a x y) : bipInc src dst a x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private lemma bipLink_inc_right {src : A → L} {dst : A → R} {a : A} {x y : L ⊕ R}
    (h : bipLink src dst a x y) : bipInc src dst a y :=
  bipLink_inc_left (bipLink_symm h)

private lemma bipLink_isLeft_ne {src : A → L} {dst : A → R} {a : A} {x y : L ⊕ R}
    (h : bipLink src dst a x y) : x.isLeft ≠ y.isLeft := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma bipInc_iff_eq_left_or_right {src : A → L} {dst : A → R} {a : A} {x y z : L ⊕ R}
    (h : bipLink src dst a x y) : bipInc src dst a z ↔ z = x ∨ z = y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases z <;> simp [bipInc, eq_comm]

private structure BipPath (src : A → L) (dst : A → R) (F : Finset A) where
  verts : List (L ⊕ R)
  arcs : List A
  verts_nodup : verts.Nodup
  len_eq : arcs.length + 1 = verts.length
  arcs_pos : 0 < arcs.length
  arcs_mem : ∀ a ∈ arcs, a ∈ F
  links : ∀ (i : ℕ) (hi : i < arcs.length),
    bipLink src dst arcs[i] (verts[i]'(by omega)) (verts[i + 1]'(by omega))

private lemma bipPath_isLeft_parity {src : A → L} {dst : A → R} {F : Finset A}
    (P : BipPath src dst F) (i : ℕ) (hi : i < P.verts.length) :
    (P.verts[i]'hi).isLeft = xor (P.verts[0]'(by have := P.len_eq; omega)).isLeft (i % 2 == 1) := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hk : k < P.arcs.length := by have := P.len_eq; omega
    have hne := bipLink_isLeft_ne (P.links k hk)
    have hprev := ih (by omega)
    cases h0 : (P.verts[0]'(by have := P.len_eq; omega)).isLeft <;>
      cases h1 : (P.verts[k]'(by omega)).isLeft <;>
      cases h2 : (P.verts[k + 1]'hi).isLeft <;>
      simp_all <;> omega

private lemma bipPath_verts_inj {src : A → L} {dst : A → R} {F : Finset A}
    (P : BipPath src dst F) {i j : ℕ} (hi : i < P.verts.length) (hj : j < P.verts.length)
    (heq : P.verts[i]'hi = P.verts[j]'hj) : i = j :=
  (P.verts_nodup.getElem_inj_iff (i := i) (j := j) (hi := hi) (hj := hj)).mp heq

private lemma bipPath_arcs_nodup {src : A → L} {dst : A → R} {F : Finset A}
    (P : BipPath src dst F) : P.arcs.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  dsimp only at heq
  ext
  dsimp only
  by_contra hne
  have hli := P.links i hi
  have hlj := P.links j hj
  rw [heq] at hli
  have hi_inc : bipInc src dst P.arcs[j] (P.verts[i]'(by have := P.len_eq; omega)) :=
    bipLink_inc_left hli
  have hi1_inc : bipInc src dst P.arcs[j] (P.verts[i + 1]'(by have := P.len_eq; omega)) :=
    bipLink_inc_right hli
  rw [bipInc_iff_eq_left_or_right hlj] at hi_inc hi1_inc
  rcases hi_inc with h1 | h1 <;> rcases hi1_inc with h2 | h2
  · have := bipPath_verts_inj P _ _ h1; omega
  · have := bipPath_verts_inj P _ _ h1; omega
  · have h1' := bipPath_verts_inj P _ _ h1
    have h2' := bipPath_verts_inj P _ _ h2
    omega
  · have := bipPath_verts_inj P _ _ h2; omega

private lemma bipPath_arcs_inj {src : A → L} {dst : A → R} {F : Finset A}
    (P : BipPath src dst F) {i j : ℕ} (hi : i < P.arcs.length) (hj : j < P.arcs.length)
    (heq : P.arcs[i]'hi = P.arcs[j]'hj) : i = j :=
  ((bipPath_arcs_nodup P).getElem_inj_iff (i := i) (j := j) (hi := hi) (hj := hj)).mp heq

private lemma bipPath_length_le [Fintype L] [Fintype R] {src : A → L} {dst : A → R} {F : Finset A}
    (P : BipPath src dst F) : P.arcs.length ≤ Fintype.card (L ⊕ R) := by
  have hle : P.verts.length ≤ Fintype.card (L ⊕ R) := P.verts_nodup.length_le_card
  have := P.len_eq
  omega

/-- Key perturbation step: any bipartite fractional matching with a fractional arc admits a
`{-1, 0, 1}` perturbation supported on fractional arcs whose vertex imbalance is zero everywhere
except possibly at vertices of fractional degree `1`. -/
private lemma bipFracMatching_perturbation [Finite L] [Finite R] [Fintype A]
    (src : A → L) (dst : A → R) [∀ a x, Decidable (bipInc src dst a x)] {y : A → ℝ}
    {a₀ : A} (ha₀ : 0 < y a₀ ∧ y a₀ < 1) :
    ∃ d : A → ℝ,
      (∃ a, d a ≠ 0) ∧
      (∀ a, d a = -1 ∨ d a = 0 ∨ d a = 1) ∧
      (∀ a, d a ≠ 0 → 0 < y a ∧ y a < 1) ∧
      (∀ x : L ⊕ R,
        (∑ a : A, if bipInc src dst a x then d a else 0) = 0 ∨
        ∃ a, (0 < y a ∧ y a < 1) ∧ bipInc src dst a x ∧
          ∀ b, (0 < y b ∧ y b < 1) → bipInc src dst b x → b = a) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : Fintype R := Fintype.ofFinite R
  let F : Finset A := Finset.univ.filter fun a => 0 < y a ∧ y a < 1
  have ha₀F : a₀ ∈ F := by simp [F, ha₀]
  have hex1 : ∃ P : BipPath src dst F, P.arcs.length = 1 := by
    refine ⟨{
      verts := [Sum.inl (src a₀), Sum.inr (dst a₀)]
      arcs := [a₀]
      verts_nodup := by simp
      len_eq := by simp
      arcs_pos := by simp
      arcs_mem := by simp [ha₀F]
      links := fun i hi => by
        have : i = 0 := by simp at hi; omega
        subst this
        exact Or.inl ⟨rfl, rfl⟩
    }, rfl⟩
  let Q : ℕ → Prop := fun k => ∃ P : BipPath src dst F, P.arcs.length = k
  let N := Fintype.card (L ⊕ R)
  have h1le : 1 ≤ N := by
    obtain ⟨P, hP⟩ := hex1
    have := bipPath_length_le P
    omega
  let kMax := Nat.findGreatest Q N
  have hkMax_ge : 1 ≤ kMax := Nat.le_findGreatest h1le hex1
  obtain ⟨P, hPlen⟩ : Q kMax := Nat.findGreatest_spec (m := 1) h1le hex1
  have hPmax : ∀ P' : BipPath src dst F, P'.arcs.length ≤ kMax := fun P' =>
    Nat.le_findGreatest (bipPath_length_le P') ⟨P', rfl⟩
  -- Helper: from a cycle of odd path segment `j..m` plus closing arc `a`, build balanced `d`
  have build_cycle : ∀ (j m : ℕ) (hjm : j < m) (hm : m ≤ P.arcs.length) (a : A)
      (haF : a ∈ F)
      (ha_link : bipLink src dst a (P.verts[m]'(by have := P.len_eq; omega))
        (P.verts[j]'(by have := P.len_eq; omega)))
      (ha_not_seg : ∀ t : Fin (m - j), P.arcs[j + t.val]'(by omega) ≠ a),
      ∃ d : A → ℝ,
        (∃ b, d b ≠ 0) ∧
        (∀ b, d b = -1 ∨ d b = 0 ∨ d b = 1) ∧
        (∀ b, d b ≠ 0 → 0 < y b ∧ y b < 1) ∧
        (∀ x : L ⊕ R,
          (∑ b : A, if bipInc src dst b x then d b else 0) = 0 ∨
          ∃ b, (0 < y b ∧ y b < 1) ∧ bipInc src dst b x ∧
            ∀ c, (0 < y c ∧ y c < 1) → bipInc src dst c x → c = b) := by
    intro j m hjm hm a haF ha_link ha_not_seg
    let len := m - j
    have hlen_pos : 0 < len := by omega
    have hpar_j := bipPath_isLeft_parity P j (by have := P.len_eq; omega)
    have hpar_m := bipPath_isLeft_parity P m (by have := P.len_eq; omega)
    have hne_par := bipLink_isLeft_ne ha_link
    have hlen_odd : len % 2 = 1 := by
      rw [hpar_j, hpar_m] at hne_par
      cases h0 : (P.verts[0]'(by have := P.len_eq; omega)).isLeft <;> simp_all <;> omega
    let d : A → ℝ := fun b =>
      (∑ t : Fin len,
        if P.arcs[j + t.val]'(by omega) = b then (-1 : ℝ) ^ t.val else 0) +
      (if a = b then (-1 : ℝ) ^ len else 0)
    have hseg_val : ∀ t : Fin len, d (P.arcs[j + t.val]'(by omega)) = (-1 : ℝ) ^ t.val := by
      intro t
      dsimp only [d]
      have hne_a : a ≠ P.arcs[j + t.val]'(by omega) := (ha_not_seg t).symm
      simp only [hne_a, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst
        have hneq : P.arcs[j + s.val]'(by omega) ≠ P.arcs[j + t.val]'(by omega) := by
          intro heq
          have := bipPath_arcs_inj P _ _ heq
          exact hst (Fin.ext (by omega))
        simp [hneq]
      · intro hnt; exact absurd (Finset.mem_univ t) hnt
    have ha_val : d a = (-1 : ℝ) ^ len := by
      dsimp only [d]
      have hsum0 : ∑ t : Fin len,
          (if P.arcs[j + t.val]'(by omega) = a then (-1 : ℝ) ^ t.val else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        simp [ha_not_seg t]
      rw [hsum0, zero_add]
      simp
    have hother_val : ∀ b, (∀ t : Fin len, P.arcs[j + t.val]'(by omega) ≠ b) → a ≠ b → d b = 0 := by
      intro b h1 h2
      dsimp only [d]
      simp only [h2, ↓reduceIte, add_zero]
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [h1 t]
    have hneg1 : (-1 : ℝ) ^ len = -1 := by
      obtain ⟨q, hq⟩ : ∃ q, len = 2 * q + 1 := ⟨len / 2, by omega⟩
      rw [hq, pow_succ, pow_mul]; norm_num
    refine ⟨d, ⟨a, by rw [ha_val, hneg1]; norm_num⟩, ?_, ?_, ?_⟩
    · intro b
      by_cases hba : a = b
      · subst hba; rw [ha_val, hneg1]; exact Or.inl rfl
      · by_cases hex : ∃ t : Fin len, P.arcs[j + t.val]'(by omega) = b
        · obtain ⟨t, rfl⟩ := hex
          rw [hseg_val t]
          rcases Nat.even_or_odd t.val with ⟨q, hq⟩ | ⟨q, hq⟩
          · rw [hq, ← two_mul, pow_mul]; right; right; norm_num
          · rw [hq, pow_succ, pow_mul]; left; norm_num
        · push Not at hex
          right; left; exact hother_val b hex hba
    · intro b hb
      by_cases hba : a = b
      · subst hba; exact (Finset.mem_filter.mp haF).2
      · by_cases hex : ∃ t : Fin len, P.arcs[j + t.val]'(by omega) = b
        · obtain ⟨t, rfl⟩ := hex
          exact (Finset.mem_filter.mp (P.arcs_mem _ (List.getElem_mem _))).2
        · push Not at hex
          exact absurd (hother_val b hex hba) hb
    · intro x
      left
      have hswap :
          (∑ b : A, if bipInc src dst b x then d b else 0) =
            (∑ t : Fin len,
              if bipInc src dst (P.arcs[j + t.val]'(by omega)) x then (-1 : ℝ) ^ t.val else 0) +
            (if bipInc src dst a x then (-1 : ℝ) ^ len else 0) := by
        have hrew : ∀ b : A, (if bipInc src dst b x then d b else 0) =
            (∑ t : Fin len,
              if P.arcs[j + t.val]'(by omega) = b then
                (if bipInc src dst b x then (-1 : ℝ) ^ t.val else 0)
              else 0) +
            (if a = b then (if bipInc src dst b x then (-1 : ℝ) ^ len else 0) else 0) := by
          intro b
          dsimp only [d]
          by_cases hx : bipInc src dst b x
          · simp [hx]
          · simp [hx]
        simp_rw [hrew, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_eq_single (P.arcs[j + t.val]'(by omega))]
          · simp
          · intro b _ hne; simp [hne.symm]
          · intro hnt; exact absurd (Finset.mem_univ _) hnt
        · rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hne; simp [hne.symm]
          · intro hnt; exact absurd (Finset.mem_univ _) hnt
      rw [hswap]
      by_cases hx_seg : ∃ r, ∃ hr : r ≤ len, P.verts[j + r]'(by have := P.len_eq; omega) = x
      · obtain ⟨r, hr, rfl⟩ := hx_seg
        have hinc_t : ∀ t : Fin len,
            bipInc src dst (P.arcs[j + t.val]'(by omega))
              (P.verts[j + r]'(by have := P.len_eq; omega)) ↔ r = t.val ∨ r = t.val + 1 := by
          intro t
          rw [bipInc_iff_eq_left_or_right (P.links (j + t.val) (by omega))]
          constructor
          · rintro (h | h)
            · left; have := bipPath_verts_inj P _ _ h; omega
            · right; have := bipPath_verts_inj P _ _ h; omega
          · rintro (h | h)
            · left; congr 1; omega
            · right; congr 1; omega
        have hinc_a : bipInc src dst a (P.verts[j + r]'(by have := P.len_eq; omega)) ↔
            r = len ∨ r = 0 := by
          rw [bipInc_iff_eq_left_or_right ha_link]
          constructor
          · rintro (h | h)
            · left; have := bipPath_verts_inj P _ _ h; omega
            · right; have := bipPath_verts_inj P _ _ h; omega
          · rintro (rfl | rfl)
            · left; congr 1; omega
            · right; simp
        by_cases hr0 : r = 0
        · subst hr0
          have ha_pos : bipInc src dst a (P.verts[j + 0]'(by have := P.len_eq; omega)) :=
            hinc_a.mpr (Or.inr rfl)
          simp only [ha_pos, ↓reduceIte, hneg1]
          let t0 : Fin len := ⟨0, hlen_pos⟩
          rw [Finset.sum_eq_single t0]
          · have h0 : bipInc src dst (P.arcs[j + t0.val]'(by omega))
                (P.verts[j + 0]'(by have := P.len_eq; omega)) := (hinc_t t0).mpr (Or.inl rfl)
            simp only [h0, ↓reduceIte, t0, pow_zero]
            ring
          · intro t _ ht0
            have hnt : ¬ bipInc src dst (P.arcs[j + t.val]'(by omega))
                (P.verts[j + 0]'(by have := P.len_eq; omega)) := by
              intro h; rcases (hinc_t t).mp h with h1 | h1
              · exact ht0 (Fin.ext h1.symm)
              · omega
            simp only [hnt, ↓reduceIte]
          · intro hnt; exact absurd (Finset.mem_univ t0) hnt
        · by_cases hrlen : r = len
          · subst hrlen
            have ha_pos : bipInc src dst a (P.verts[j + len]'(by have := P.len_eq; omega)) :=
              hinc_a.mpr (Or.inl rfl)
            simp only [ha_pos, ↓reduceIte, hneg1]
            let tl : Fin len := ⟨len - 1, by omega⟩
            rw [Finset.sum_eq_single tl]
            · have hl : bipInc src dst (P.arcs[j + tl.val]'(by omega))
                  (P.verts[j + len]'(by have := P.len_eq; omega)) :=
                (hinc_t tl).mpr (Or.inr (by dsimp [tl]; omega))
              simp only [hl, ↓reduceIte]
              have heven : (-1 : ℝ) ^ tl.val = 1 := by
                obtain ⟨q, hq⟩ : ∃ q, len = 2 * q + 1 := ⟨len / 2, by omega⟩
                have hsub : tl.val = 2 * q := by dsimp [tl]; omega
                rw [hsub, pow_mul]; norm_num
              linarith
            · intro t _ htl
              have hnt : ¬ bipInc src dst (P.arcs[j + t.val]'(by omega))
                  (P.verts[j + len]'(by have := P.len_eq; omega)) := by
                intro h; rcases (hinc_t t).mp h with h1 | h1
                · omega
                · exact htl (Fin.ext (by dsimp [tl]; omega))
              simp only [hnt, ↓reduceIte]
            · intro hnt; exact absurd (Finset.mem_univ tl) hnt
          · have ha_neg : ¬ bipInc src dst a (P.verts[j + r]'(by have := P.len_eq; omega)) := by
              intro h; rcases hinc_a.mp h with h1 | h1 <;> omega
            simp only [ha_neg, ↓reduceIte, add_zero]
            let t1 : Fin len := ⟨r - 1, by omega⟩
            let t2 : Fin len := ⟨r, by omega⟩
            have htne : t1 ≠ t2 := fun h => by
              have := congrArg Fin.val h; dsimp [t1, t2] at this; omega
            have hpair : ∑ t : Fin len,
                (if bipInc src dst (P.arcs[j + t.val]'(by omega))
                  (P.verts[j + r]'(by have := P.len_eq; omega)) then (-1 : ℝ) ^ t.val else 0) =
                (-1 : ℝ) ^ t1.val + (-1 : ℝ) ^ t2.val := by
              rw [← Finset.sum_subset (Finset.subset_univ ({t1, t2} : Finset (Fin len)))]
              · rw [Finset.sum_pair htne]
                have h1 : bipInc src dst (P.arcs[j + t1.val]'(by omega))
                    (P.verts[j + r]'(by have := P.len_eq; omega)) :=
                  (hinc_t t1).mpr (Or.inr (by dsimp [t1]; omega))
                have h2 : bipInc src dst (P.arcs[j + t2.val]'(by omega))
                    (P.verts[j + r]'(by have := P.len_eq; omega)) :=
                  (hinc_t t2).mpr (Or.inl rfl)
                simp only [h1, h2, ↓reduceIte]
              · intro t _ hnot
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                have hnt : ¬ bipInc src dst (P.arcs[j + t.val]'(by omega))
                    (P.verts[j + r]'(by have := P.len_eq; omega)) := by
                  intro h; rcases (hinc_t t).mp h with h1 | h1
                  · exact hnot.2 (Fin.ext (by dsimp [t2]; omega))
                  · exact hnot.1 (Fin.ext (by dsimp [t1]; omega))
                simp only [hnt, ↓reduceIte]
            rw [hpair]
            have hpow : (-1 : ℝ) ^ t2.val = - (-1 : ℝ) ^ t1.val := by
              have hval : t2.val = t1.val + 1 := by dsimp [t1, t2]; omega
              rw [hval, pow_succ]; ring
            linarith
      · push Not at hx_seg
        have hno_a : ¬ bipInc src dst a x := by
          intro h
          rw [bipInc_iff_eq_left_or_right ha_link] at h
          rcases h with rfl | rfl
          · exact hx_seg len (le_refl _) (by congr 1; omega)
          · exact hx_seg 0 (Nat.zero_le _) (by simp)
        simp only [hno_a, ↓reduceIte, add_zero]
        refine Finset.sum_eq_zero fun t _ => ?_
        have hnt : ¬ bipInc src dst (P.arcs[j + t.val]'(by omega)) x := by
          intro h
          rw [bipInc_iff_eq_left_or_right (P.links (j + t.val) (by omega))] at h
          rcases h with rfl | rfl
          · exact hx_seg t.val (by omega) rfl
          · exact hx_seg (t.val + 1) (by omega) (by congr 1)
        simp only [hnt, ↓reduceIte]
  -- Case 1: last vertex `P.verts[kMax]` has an `F`-arc distinct from `P.arcs[kMax - 1]`
  by_cases hEnd : ∃ a ∈ F, bipInc src dst a (P.verts[kMax]'(by have := P.len_eq; omega)) ∧
      a ≠ P.arcs[kMax - 1]'(by omega)
  · obtain ⟨a, haF, ha_inc, ha_ne⟩ := hEnd
    have hex_other : ∃ w', bipLink src dst a (P.verts[kMax]'(by have := P.len_eq; omega)) w' := by
      cases hvk : P.verts[kMax]'(by have := P.len_eq; omega) with
      | inl u =>
        rw [hvk] at ha_inc
        exact ⟨Sum.inr (dst a), Or.inl ⟨by dsimp only [bipInc] at ha_inc; rw [ha_inc], rfl⟩⟩
      | inr v =>
        rw [hvk] at ha_inc
        exact ⟨Sum.inl (src a), Or.inr ⟨by dsimp only [bipInc] at ha_inc; rw [ha_inc], rfl⟩⟩
    obtain ⟨w', hw'_link⟩ := hex_other
    have hw'_mem : w' ∈ P.verts := by
      by_contra hw'_nmem
      let P' : BipPath src dst F := {
        verts := P.verts ++ [w']
        arcs := P.arcs ++ [a]
        verts_nodup := by
          rw [List.nodup_append]
          refine ⟨P.verts_nodup, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
          simp only [List.mem_singleton] at hy; subst hy; subst hxy
          exact hw'_nmem hx
        len_eq := by simp [P.len_eq]
        arcs_pos := by simp
        arcs_mem := fun b hb => by
          simp only [List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact P.arcs_mem b hb
          · exact haF
        links := fun i hi => by
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < P.arcs.length
          · rw [List.getElem_append_left hlt,
                List.getElem_append_left (by have := P.len_eq; omega),
                List.getElem_append_left (by have := P.len_eq; omega)]
            exact P.links i hlt
          · have hi_eq : i = P.arcs.length := by omega
            subst hi_eq
            rw [List.getElem_append_right (le_refl _),
                List.getElem_append_left (by have := P.len_eq; omega),
                List.getElem_append_right (by have := P.len_eq; omega)]
            have hidx : P.arcs.length + 1 - P.verts.length = 0 := by have := P.len_eq; omega
            simp only [Nat.sub_self, List.getElem_singleton, hidx]
            convert hw'_link using 2
      }
      have hle := hPmax P'
      simp [P', hPlen] at hle
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hw'_mem
    have hjk : j < kMax := by
      have hjne : j ≠ kMax := by
        intro heq; subst heq
        have := bipLink_isLeft_ne hw'_link
        rw [hj_eq] at this
        exact this rfl
      have := P.len_eq; omega
    have hnot_seg : ∀ t : Fin (kMax - j), P.arcs[j + t.val]'(by omega) ≠ a := by
      intro t heq
      have hinc_end := bipLink_inc_left hw'_link
      rw [← heq, bipInc_iff_eq_left_or_right (P.links (j + t.val) (by omega))] at hinc_end
      rcases hinc_end with h1 | h1
      · have := bipPath_verts_inj P _ _ h1; omega
      · have hidx : j + t.val + 1 = kMax := (bipPath_verts_inj P _ _ h1).symm
        apply ha_ne
        rw [← heq]
        congr 1; omega
    exact build_cycle j kMax hjk (by omega) a haF (by rw [hj_eq]; exact hw'_link) hnot_seg
  -- Case 2: first vertex `P.verts[0]` has an `F`-arc distinct from `P.arcs[0]`
  · by_cases hStart : ∃ a ∈ F, bipInc src dst a (P.verts[0]'(by have := P.len_eq; omega)) ∧
        a ≠ P.arcs[0]'(by omega)
    · obtain ⟨a, haF, ha_inc, ha_ne⟩ := hStart
      have hex_other : ∃ w', bipLink src dst a w' (P.verts[0]'(by have := P.len_eq; omega)) := by
        cases hv0 : P.verts[0]'(by have := P.len_eq; omega) with
        | inl u =>
          rw [hv0] at ha_inc
          exact ⟨Sum.inr (dst a), Or.inr ⟨rfl, by dsimp only [bipInc] at ha_inc; rw [ha_inc]⟩⟩
        | inr v =>
          rw [hv0] at ha_inc
          exact ⟨Sum.inl (src a), Or.inl ⟨rfl, by dsimp only [bipInc] at ha_inc; rw [ha_inc]⟩⟩
      obtain ⟨w', hw'_link⟩ := hex_other
      have hw'_mem : w' ∈ P.verts := by
        by_contra hw'_nmem
        let P' : BipPath src dst F := {
          verts := w' :: P.verts
          arcs := a :: P.arcs
          verts_nodup := List.nodup_cons.mpr ⟨hw'_nmem, P.verts_nodup⟩
          len_eq := by simp [P.len_eq]
          arcs_pos := by simp
          arcs_mem := fun b hb => by
            simp only [List.mem_cons] at hb
            rcases hb with rfl | hb
            · exact haF
            · exact P.arcs_mem b hb
          links := fun i hi => by
            cases i with
            | zero => exact hw'_link
            | succ i =>
              simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
              exact P.links i hi
        }
        have hle := hPmax P'
        simp [P', hPlen] at hle
      obtain ⟨m, hm, hm_eq⟩ := List.getElem_of_mem hw'_mem
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        have := bipLink_isLeft_ne hw'_link
        rw [hm_eq] at this
        exact this rfl
      have hm_le : m ≤ P.arcs.length := by have := P.len_eq; omega
      have hnot_seg : ∀ t : Fin (m - 0), P.arcs[0 + t.val]'(by omega) ≠ a := by
        intro t heq
        have hinc0 := bipLink_inc_right hw'_link
        rw [← heq, bipInc_iff_eq_left_or_right (P.links (0 + t.val) (by omega))] at hinc0
        rcases hinc0 with h1 | h1
        · have ht0 : t.val = 0 := by have := bipPath_verts_inj P _ _ h1; omega
          apply ha_ne
          rw [← heq]
          congr 1; omega
        · have := bipPath_verts_inj P _ _ h1; omega
      exact build_cycle 0 m hm_pos hm_le a haF (by rw [hm_eq]; exact hw'_link) hnot_seg
    -- Case 3: neither endpoint has another `F`-arc -> alternate along `P`!
    · push Not at hEnd hStart
      let d : A → ℝ := fun b =>
        ∑ t : Fin kMax, if P.arcs[t.val]'(by omega) = b then (-1 : ℝ) ^ t.val else 0
      have hpath_val : ∀ t : Fin kMax, d (P.arcs[t.val]'(by omega)) = (-1 : ℝ) ^ t.val := by
        intro t
        dsimp only [d]
        rw [Finset.sum_eq_single t]
        · simp
        · intro s _ hst
          have hneq : P.arcs[s.val]'(by omega) ≠ P.arcs[t.val]'(by omega) := by
            intro heq; exact hst (Fin.ext (bipPath_arcs_inj P _ _ heq))
          simp [hneq]
        · intro hnt; exact absurd (Finset.mem_univ t) hnt
      have hother_val : ∀ b, (∀ t : Fin kMax, P.arcs[t.val]'(by omega) ≠ b) → d b = 0 := by
        intro b h1
        dsimp only [d]
        refine Finset.sum_eq_zero fun t _ => ?_
        simp [h1 t]
      let t0 : Fin kMax := ⟨0, hkMax_ge⟩
      have hd0 : d (P.arcs[0]'(by omega)) ≠ 0 := by
        have h0 := hpath_val t0
        dsimp only [t0] at h0
        rw [h0]
        norm_num
      refine ⟨d, ⟨P.arcs[0]'(by omega), hd0⟩,
        ?_, ?_, ?_⟩
      · intro b
        by_cases hex : ∃ t : Fin kMax, P.arcs[t.val]'(by omega) = b
        · obtain ⟨t, rfl⟩ := hex
          rw [hpath_val t]
          rcases Nat.even_or_odd t.val with ⟨q, hq⟩ | ⟨q, hq⟩
          · rw [hq, ← two_mul, pow_mul]; right; right; norm_num
          · rw [hq, pow_succ, pow_mul]; left; norm_num
        · push Not at hex
          right; left; exact hother_val b hex
      · intro b hb
        by_cases hex : ∃ t : Fin kMax, P.arcs[t.val]'(by omega) = b
        · obtain ⟨t, rfl⟩ := hex
          exact (Finset.mem_filter.mp (P.arcs_mem _ (List.getElem_mem _))).2
        · push Not at hex
          exact absurd (hother_val b hex) hb
      · intro x
        by_cases hx0 : x = P.verts[0]'(by have := P.len_eq; omega)
        · right
          refine ⟨P.arcs[0]'(by omega),
            (Finset.mem_filter.mp (P.arcs_mem _ (List.getElem_mem _))).2,
            by rw [hx0]; exact bipLink_inc_left (P.links 0 (by omega)),
            fun b hb hbinc => hStart b (by simp [F, hb]) (by rwa [← hx0])⟩
        · by_cases hxk : x = P.verts[kMax]'(by have := P.len_eq; omega)
          · right
            refine ⟨P.arcs[kMax - 1]'(by omega),
              (Finset.mem_filter.mp (P.arcs_mem _ (List.getElem_mem _))).2,
              by rw [hxk]; convert bipLink_inc_right (P.links (kMax - 1) (by omega)) using 2; omega,
              fun b hb hbinc => hEnd b (by simp [F, hb]) (by rwa [← hxk])⟩
          · left
            have hswap :
                (∑ b : A, if bipInc src dst b x then d b else 0) =
                  ∑ t : Fin kMax,
                    if bipInc src dst (P.arcs[t.val]'(by omega)) x then
                      (-1 : ℝ) ^ t.val
                    else 0 := by
              have hrew : ∀ b : A, (if bipInc src dst b x then d b else 0) =
                  ∑ t : Fin kMax,
                    if P.arcs[t.val]'(by omega) = b then
                      (if bipInc src dst b x then (-1 : ℝ) ^ t.val else 0)
                    else 0 := by
                intro b; dsimp only [d]
                by_cases hx : bipInc src dst b x <;> simp [hx]
              simp_rw [hrew]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_eq_single (P.arcs[t.val]'(by omega))]
              · simp
              · intro b _ hne; simp [hne.symm]
              · intro hnt; exact absurd (Finset.mem_univ _) hnt
            rw [hswap]
            by_cases hx_in : ∃ r, ∃ hr : r ≤ kMax, P.verts[r]'(by have := P.len_eq; omega) = x
            · obtain ⟨r, hr, rfl⟩ := hx_in
              have hr0 : r ≠ 0 := fun h => hx0 (by subst h; rfl)
              have hrk : r ≠ kMax := fun h => hxk (by subst h; rfl)
              have hinc_t : ∀ t : Fin kMax,
                  bipInc src dst (P.arcs[t.val]'(by omega))
                    (P.verts[r]'(by have := P.len_eq; omega)) ↔ r = t.val ∨ r = t.val + 1 := by
                intro t
                rw [bipInc_iff_eq_left_or_right (P.links t.val (by omega))]
                constructor
                · rintro (h | h)
                  · left; exact bipPath_verts_inj P _ _ h
                  · right; exact bipPath_verts_inj P _ _ h
                · rintro (h | h)
                  · left; congr 1
                  · right; congr 1
              let t1 : Fin kMax := ⟨r - 1, by omega⟩
              let t2 : Fin kMax := ⟨r, by omega⟩
              have htne : t1 ≠ t2 := fun h => by
                have := congrArg Fin.val h; dsimp [t1, t2] at this; omega
              have hpair : ∑ t : Fin kMax,
                  (if bipInc src dst (P.arcs[t.val]'(by omega))
                    (P.verts[r]'(by have := P.len_eq; omega)) then (-1 : ℝ) ^ t.val else 0) =
                  (-1 : ℝ) ^ t1.val + (-1 : ℝ) ^ t2.val := by
                rw [← Finset.sum_subset (Finset.subset_univ ({t1, t2} : Finset (Fin kMax)))]
                · rw [Finset.sum_pair htne]
                  have h1 : bipInc src dst (P.arcs[t1.val]'(by omega))
                      (P.verts[r]'(by have := P.len_eq; omega)) :=
                    (hinc_t t1).mpr (Or.inr (by dsimp [t1]; omega))
                  have h2 : bipInc src dst (P.arcs[t2.val]'(by omega))
                      (P.verts[r]'(by have := P.len_eq; omega)) :=
                    (hinc_t t2).mpr (Or.inl rfl)
                  simp only [h1, h2, ↓reduceIte]
                · intro t _ hnot
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                  have hnt : ¬ bipInc src dst (P.arcs[t.val]'(by omega))
                      (P.verts[r]'(by have := P.len_eq; omega)) := by
                    intro h; rcases (hinc_t t).mp h with h1 | h1
                    · exact hnot.2 (Fin.ext (by dsimp [t2]; omega))
                    · exact hnot.1 (Fin.ext (by dsimp [t1]; omega))
                  simp only [hnt, ↓reduceIte]
              rw [hpair]
              have hpow : (-1 : ℝ) ^ t2.val = - (-1 : ℝ) ^ t1.val := by
                have hval : t2.val = t1.val + 1 := by dsimp [t1, t2]; omega
                rw [hval, pow_succ]; ring
              linarith
            · push Not at hx_in
              refine Finset.sum_eq_zero fun t _ => ?_
              have hnt : ¬ bipInc src dst (P.arcs[t.val]'(by omega)) x := by
                intro h
                rw [bipInc_iff_eq_left_or_right (P.links t.val (by omega))] at h
                rcases h with rfl | rfl
                · exact hx_in t.val (by omega) rfl
                · exact hx_in (t.val + 1) (by omega) rfl
              simp only [hnt, ↓reduceIte]

/-- Bipartite matching polytope integrality: every fractional matching on a finite bipartite
multigraph is a finite positive convex combination of integral matchings. -/
theorem exists_convexComb_bipIntMatchings [Finite L] [Finite R] [Fintype A]
    (src : A → L) (dst : A → R) {y : A → ℝ} (hy : IsBipFracMatching src dst y) :
    ∃ (k : ℕ) (lam : Fin k → ℝ) (Y : Fin k → A → ℝ),
      (∀ i, 0 < lam i) ∧ (∑ i, lam i = 1) ∧
      (∀ i, IsBipIntMatching src dst (Y i)) ∧
      (∀ a, y a = ∑ i, lam i * Y i a) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : Fintype R := Fintype.ofFinite R
  let fracCard : (A → ℝ) → ℕ := fun z => (Finset.univ.filter fun a => 0 < z a ∧ z a < 1).card
  suffices h : ∀ n (z : A → ℝ), IsBipFracMatching src dst z → fracCard z ≤ n →
      ∃ (k : ℕ) (lam : Fin k → ℝ) (Y : Fin k → A → ℝ),
        (∀ i, 0 < lam i) ∧ (∑ i, lam i = 1) ∧
        (∀ i, IsBipIntMatching src dst (Y i)) ∧
        (∀ a, z a = ∑ i, lam i * Y i a) from
    h (fracCard y) y hy (le_refl _)
  intro n
  induction n with
  | zero =>
    intro z hz hcard
    have hzero : Finset.univ.filter (fun a => 0 < z a ∧ z a < 1) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hint : IsBipIntMatching src dst z := by
      refine ⟨hz, fun a => ?_⟩
      have hle1 : z a ≤ 1 := by
        have hmem : a ∈ Finset.univ.filter (fun b => src b = src a) := by simp
        calc
          z a ≤ ∑ b ∈ Finset.univ.filter (fun b => src b = src a), z b :=
            Finset.single_le_sum (fun b _ => hz.nonneg b) hmem
          _ ≤ 1 := hz.left_le (src a)
      by_contra hne
      push Not at hne
      have hpos : 0 < z a := lt_of_le_of_ne (hz.nonneg a) (Ne.symm hne.1)
      have hlt : z a < 1 := lt_of_le_of_ne hle1 hne.2
      have hmem : a ∈ Finset.univ.filter (fun a => 0 < z a ∧ z a < 1) := by simp [hpos, hlt]
      rw [hzero] at hmem
      exact Finset.notMem_empty a hmem
    refine ⟨1, fun _ => 1, fun _ => z, fun _ => by norm_num, by simp, fun _ => hint, ?_⟩
    intro a; simp
  | succ n ih =>
    intro z hz hcard
    let F := Finset.univ.filter fun a => 0 < z a ∧ z a < 1
    by_cases hFe : F = ∅
    · exact ih z hz (by have : fracCard z = 0 := Finset.card_eq_zero.mpr hFe; omega)
    · obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFe
      have ha₀' : 0 < z a₀ ∧ z a₀ < 1 := (Finset.mem_filter.mp ha₀).2
      obtain ⟨d, ⟨a₁, hd1⟩, hdvals, hdsupp, hdbal⟩ :=
        bipFracMatching_perturbation src dst ha₀'
      let S := Finset.univ.filter fun a => d a ≠ 0
      have hSne : S.Nonempty := ⟨a₁, by simp [S, hd1]⟩
      let stepPlus : A → ℝ := fun a => if d a = 1 then 1 - z a else z a
      let stepMinus : A → ℝ := fun a => if d a = 1 then z a else 1 - z a
      let εp := S.inf' hSne stepPlus
      let εm := S.inf' hSne stepMinus
      have hεp_pos : 0 < εp := by
        rw [Finset.lt_inf'_iff]
        intro a ha
        have hza := hdsupp a (Finset.mem_filter.mp ha).2
        dsimp only [stepPlus]; split_ifs <;> linarith
      have hεm_pos : 0 < εm := by
        rw [Finset.lt_inf'_iff]
        intro a ha
        have hza := hdsupp a (Finset.mem_filter.mp ha).2
        dsimp only [stepMinus]; split_ifs <;> linarith
      have hstep : ∀ (σ : ℝ) (ε : ℝ)
          (hεle : ∀ a ∈ S, 0 ≤ z a + σ * ε * d a ∧ z a + σ * ε * d a ≤ 1)
          (hεhit : ∃ a ∈ S, z a + σ * ε * d a = 0 ∨ z a + σ * ε * d a = 1),
          let z' := fun a => z a + σ * ε * d a
          IsBipFracMatching src dst z' ∧ fracCard z' ≤ n := by
        intro σ ε hεle hεhit z'
        have hz'_bounds : ∀ a, 0 ≤ z' a ∧ z' a ≤ 1 := by
          intro a
          by_cases haS : a ∈ S
          · exact hεle a haS
          · have hd0 : d a = 0 := by simpa [S] using haS
            have hza : z' a = z a := by simp [z', hd0]
            rw [hza]
            refine ⟨hz.nonneg a, ?_⟩
            have hmem : a ∈ Finset.univ.filter (fun b => src b = src a) := by simp
            exact le_trans (Finset.single_le_sum (fun b _ => hz.nonneg b) hmem) (hz.left_le (src a))
        have hvert_le : ∀ x : L ⊕ R,
            (∑ a : A, if bipInc src dst a x then z' a else 0) ≤ 1 := by
          intro x
          rcases hdbal x with hbal0 | ⟨a_u, ha_uF, ha_uinc, ha_uuniq⟩
          · have hsum :
                (∑ a : A, if bipInc src dst a x then z' a else 0) =
                  (∑ a : A, if bipInc src dst a x then z a else 0) +
                  σ * ε * (∑ a : A, if bipInc src dst a x then d a else 0) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases hx : bipInc src dst a x <;> simp [hx, z']
            rw [hsum, hbal0, mul_zero, add_zero]
            cases x with
            | inl u =>
              have h := hz.left_le u
              rw [bipLeftLoad_eq_sum_ite] at h
              refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h
              by_cases h1 : src a = u <;> simp [bipInc, h1]
            | inr v =>
              have h := hz.right_le v
              rw [bipRightLoad_eq_sum_ite] at h
              refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h
              by_cases h1 : dst a = v <;> simp [bipInc, h1]
          · have hother0 : ∀ b, bipInc src dst b x → b ≠ a_u → z' b = 0 := by
              intro b hbinc hbne
              have hb_notF : ¬ (0 < z b ∧ z b < 1) := fun hbF => hbne (ha_uuniq b hbF hbinc)
              have hdb0 : d b = 0 := by
                by_contra hdnz; exact hb_notF (hdsupp b hdnz)
              have hzb0 : z b = 0 := by
                have hzb_nn : 0 ≤ z b := hz.nonneg b
                have hzb_le1 : z b ≤ 1 := by
                  have hmem : b ∈ Finset.univ.filter (fun c => src c = src b) := by simp
                  exact le_trans (Finset.single_le_sum (fun c _ => hz.nonneg c) hmem)
                    (hz.left_le (src b))
                by_contra hnz
                have hzb_pos : 0 < z b := lt_of_le_of_ne hzb_nn (Ne.symm hnz)
                have hzb_eq1 : z b = 1 := by
                  by_contra hne1
                  exact hb_notF ⟨hzb_pos, lt_of_le_of_ne hzb_le1 hne1⟩
                have hpair : z b + z a_u ≤ 1 := by
                  have hle : z b + z a_u ≤ ∑ c : A, if bipInc src dst c x then z c else 0 := by
                    calc
                      z b + z a_u = ∑ c ∈ ({b, a_u} : Finset A),
                          if bipInc src dst c x then z c else 0 := by
                        rw [Finset.sum_pair hbne]; simp [hbinc, ha_uinc]
                      _ ≤ ∑ c : A, if bipInc src dst c x then z c else 0 :=
                        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => by
                          split_ifs <;> [exact hz.nonneg c; exact le_refl 0]
                  cases x with
                  | inl u =>
                    have h := hz.left_le u
                    rw [bipLeftLoad, Finset.sum_filter] at h
                    exact le_trans hle h
                  | inr v =>
                    have h := hz.right_le v
                    rw [bipRightLoad, Finset.sum_filter] at h
                    exact le_trans hle h
                linarith [ha_uF.1]
              simp [z', hzb0, hdb0]
            rw [Finset.sum_eq_single a_u]
            · simp only [ha_uinc, ↓reduceIte]; exact (hz'_bounds a_u).2
            · intro b _ hbne
              by_cases hbinc : bipInc src dst b x
              · simp [hbinc, hother0 b hbinc hbne]
              · simp [hbinc]
            · intro hnot; exact absurd (Finset.mem_univ a_u) hnot
        refine ⟨⟨fun a => (hz'_bounds a).1,
          fun u => by
            rw [bipLeftLoad_eq_sum_ite]
            have h := hvert_le (Sum.inl u)
            refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h
            by_cases h1 : src a = u <;> simp [bipInc, h1],
          fun v => by
            rw [bipRightLoad_eq_sum_ite]
            have h := hvert_le (Sum.inr v)
            refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h
            by_cases h1 : dst a = v <;> simp [bipInc, h1]⟩,
          ?_⟩
        let F' := Finset.univ.filter fun a => 0 < z' a ∧ z' a < 1
        have hsub : F' ⊆ F := by
          intro a ha
          by_cases haS : a ∈ S
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hdsupp a (Finset.mem_filter.mp haS).2⟩
          · have hd0 : d a = 0 := by simpa [S] using haS
            have hza : z' a = z a := by simp [z', hd0]
            simp only [F', F, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            rwa [← hza]
        obtain ⟨a_hit, ha_hitS, ha_hit⟩ := hεhit
        have ha_hitF : a_hit ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdsupp a_hit (Finset.mem_filter.mp ha_hitS).2⟩
        have ha_hit_notF' : a_hit ∉ F' := by
          simp only [F', Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨h1, h2⟩
          rcases ha_hit with h0 | h1' <;> linarith
        have hss : F' ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq =>
          ha_hit_notF' (heq ▸ ha_hitF)⟩
        have hlt := Finset.card_lt_card hss
        change F'.card ≤ n
        have : F.card ≤ n + 1 := hcard
        omega
      obtain ⟨ap, hapS, hap_eq⟩ := Finset.exists_mem_eq_inf' hSne stepPlus
      obtain ⟨am, hamS, ham_eq⟩ := Finset.exists_mem_eq_inf' hSne stepMinus
      have hp_res := hstep 1 εp
        (fun a haS => by
          have hle : εp ≤ stepPlus a := Finset.inf'_le stepPlus haS
          have hza := hdsupp a (Finset.mem_filter.mp haS).2
          rcases hdvals a with hda | hda | hda
          · simp only [stepPlus, hda, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hle
            rw [hda]; constructor <;> linarith
          · exact absurd hda (Finset.mem_filter.mp haS).2
          · simp only [stepPlus, hda, ↓reduceIte] at hle
            rw [hda]; constructor <;> linarith)
        ⟨ap, hapS, by
          have hεp_eq : εp = stepPlus ap := hap_eq
          rcases hdvals ap with hda | hda | hda
          · left
            have h1 : εp = z ap := by
              rw [hεp_eq]; simp [stepPlus, hda, show (-1 : ℝ) ≠ 1 by norm_num]
            rw [hda, h1]; ring
          · exact absurd hda (Finset.mem_filter.mp hapS).2
          · right
            have h1 : εp = 1 - z ap := by rw [hεp_eq]; simp [stepPlus, hda]
            rw [hda, h1]; ring⟩
      have hm_res := hstep (-1) εm
        (fun a haS => by
          have hle : εm ≤ stepMinus a := Finset.inf'_le stepMinus haS
          have hza := hdsupp a (Finset.mem_filter.mp haS).2
          rcases hdvals a with hda | hda | hda
          · simp only [stepMinus, hda, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hle
            rw [hda]; constructor <;> linarith
          · exact absurd hda (Finset.mem_filter.mp haS).2
          · simp only [stepMinus, hda, ↓reduceIte] at hle
            rw [hda]; constructor <;> linarith)
        ⟨am, hamS, by
          have hεm_eq : εm = stepMinus am := ham_eq
          rcases hdvals am with hda | hda | hda
          · right
            have h1 : εm = 1 - z am := by
              rw [hεm_eq]; simp [stepMinus, hda, show (-1 : ℝ) ≠ 1 by norm_num]
            rw [hda, h1]; ring
          · exact absurd hda (Finset.mem_filter.mp hamS).2
          · left
            have h1 : εm = z am := by rw [hεm_eq]; simp [stepMinus, hda]
            rw [hda, h1]; ring⟩
      obtain ⟨kp, lamp, Yp, hlamp_pos, hlamp_sum, hYp_int, hYp_eq⟩ := ih _ hp_res.1 hp_res.2
      obtain ⟨km, lamm, Ym, hlamm_pos, hlamm_sum, hYm_int, hYm_eq⟩ := ih _ hm_res.1 hm_res.2
      let w1 := εm / (εp + εm)
      let w2 := εp / (εp + εm)
      have hden_pos : 0 < εp + εm := by linarith
      have hw1_pos : 0 < w1 := div_pos hεm_pos hden_pos
      have hw2_pos : 0 < w2 := div_pos hεp_pos hden_pos
      have hw_sum : w1 + w2 = 1 := by
        dsimp only [w1, w2]; rw [← add_div, add_comm, div_self (ne_of_gt hden_pos)]
      refine ⟨kp + km,
        Fin.addCases (fun i => w1 * lamp i) (fun j => w2 * lamm j),
        Fin.addCases Yp Ym, ?_, ?_, ?_, ?_⟩
      · intro idx
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · simp [mul_pos hw1_pos (hlamp_pos i)]
        · simp [mul_pos hw2_pos (hlamm_pos j)]
      · rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum,
          hlamp_sum, hlamm_sum, mul_one]
        exact hw_sum
      · intro idx
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · simpa using hYp_int i
        · simpa using hYm_int j
      · intro a
        rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum,
          ← hYp_eq a, ← hYm_eq a]
        have hcomb : w1 * (z a + 1 * (εp * d a)) + w2 * (z a + -1 * (εm * d a)) = z a := by
          dsimp only [w1, w2]
          field_simp [ne_of_gt hden_pos]
          ring
        exact hcomb.symm

end BipartiteIntegrality

/-! ### Balinski's Half-Integrality Theorem and Lemma 1 (`main.tex:260, 353-364`) -/

section BalinskiAndLemma1

variable {V : Type u} {E : Type v} [Fintype E]

/-- **Balinski's (1965) Half-Integrality Theorem** (cited at `main.tex:260, 357`):
every fractional-matching `M` on a finite loopless multigraph `G` is a positive convex combination
of half-matchings `M_i`. -/
theorem exists_convexComb_halfMatchings [Finite V] {G : Multigraph V E} (hG : G.IsLoopless)
    {M : E → ℝ} (hM : IsFractionalMatching G M) :
    ∃ (k : ℕ) (lam : Fin k → ℝ) (Ms : Fin k → E → ℝ),
      (∀ i, 0 < lam i) ∧ (∑ i, lam i = 1) ∧
      (∀ i, IsHalfMatching G (Ms i)) ∧
      (∀ e, M e = ∑ i, lam i * Ms i e) := by
  classical
  let endL : E → V := fun e => (G.exists_isLink e).choose
  let endR : E → V := fun e => (G.exists_isLink e).choose_spec.choose
  have hlink : ∀ e, G.IsLink e (endL e) (endR e) := fun e =>
    (G.exists_isLink e).choose_spec.choose_spec
  have hne : ∀ e, endL e ≠ endR e := fun e => hG.ne_of_isLink (hlink e)
  let src : E × Bool → V := fun ⟨e, b⟩ => if b then endR e else endL e
  let dst : E × Bool → V := fun ⟨e, b⟩ => if b then endL e else endR e
  let y : E × Bool → ℝ := fun ⟨e, _⟩ => M e
  have hsum_src : ∀ u : V, bipLeftLoad src y u = vertexLoad G M u := by
    intro u
    rw [bipLeftLoad, vertexLoad_eq]
    have hsplit :
        ∑ a ∈ Finset.univ.filter (fun a : E × Bool => src a = u), y a =
          (∑ e ∈ Finset.univ.filter (fun e => endL e = u), M e) +
          (∑ e ∈ Finset.univ.filter (fun e => endR e = u), M e) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type_right]
      simp [src, y, Finset.sum_filter, add_comm]
    rw [hsplit, ← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_incEdges,
        Multigraph.inc_iff, (hlink e).ends_eq, Sym2.mem_iff]
      tauto
    · rw [Finset.disjoint_filter]
      intro e _ h1 h2
      exact hne e (h1.trans h2.symm)
  have hsum_dst : ∀ v : V, bipRightLoad dst y v = vertexLoad G M v := by
    intro v
    rw [bipRightLoad, vertexLoad_eq]
    have hsplit :
        ∑ a ∈ Finset.univ.filter (fun a : E × Bool => dst a = v), y a =
          (∑ e ∈ Finset.univ.filter (fun e => endR e = v), M e) +
          (∑ e ∈ Finset.univ.filter (fun e => endL e = v), M e) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type_right]
      simp [dst, y, Finset.sum_filter, add_comm]
    rw [hsplit, ← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_incEdges,
        Multigraph.inc_iff, (hlink e).ends_eq, Sym2.mem_iff]
      tauto
    · rw [Finset.disjoint_filter]
      intro e _ h1 h2
      exact hne e (h2.trans h1.symm)
  have hy : IsBipFracMatching src dst y :=
    ⟨fun ⟨e, _⟩ => hM.nonneg e,
     fun u => by rw [hsum_src u]; exact hM.vertexLoad_le_one u,
     fun v => by rw [hsum_dst v]; exact hM.vertexLoad_le_one v⟩
  obtain ⟨k, lam, Y, hlam_pos, hlam_sum, hY_int, hY_eq⟩ :=
    exists_convexComb_bipIntMatchings src dst hy
  let Ms : Fin k → E → ℝ := fun i e => (Y i (e, false) + Y i (e, true)) / 2
  refine ⟨k, lam, Ms, hlam_pos, hlam_sum, ?_, ?_⟩
  · intro i
    have hYi := hY_int i
    refine ⟨⟨fun e => ?_, fun u => ?_⟩, fun e => ?_⟩
    · dsimp only [Ms]
      linarith [hYi.toFrac.nonneg (e, false), hYi.toFrac.nonneg (e, true)]
    · rw [vertexLoad_eq]
      have hsplit :
          ∑ e ∈ incEdges G u, Ms i e =
            (bipLeftLoad src (Y i) u + bipRightLoad dst (Y i) u) / 2 := by
        have h1 : bipLeftLoad src (Y i) u =
            (∑ e ∈ Finset.univ.filter (fun e => endL e = u), Y i (e, false)) +
            (∑ e ∈ Finset.univ.filter (fun e => endR e = u), Y i (e, true)) := by
          rw [bipLeftLoad, Finset.sum_filter, Fintype.sum_prod_type_right]
          simp [src, Finset.sum_filter, add_comm]
        have h2 : bipRightLoad dst (Y i) u =
            (∑ e ∈ Finset.univ.filter (fun e => endR e = u), Y i (e, false)) +
            (∑ e ∈ Finset.univ.filter (fun e => endL e = u), Y i (e, true)) := by
          rw [bipRightLoad, Finset.sum_filter, Fintype.sum_prod_type_right]
          simp [dst, Finset.sum_filter, add_comm]
        have hinc : incEdges G u =
            (Finset.univ.filter fun e => endL e = u) ∪
            (Finset.univ.filter fun e => endR e = u) := by
          ext e
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_incEdges,
            Multigraph.inc_iff, (hlink e).ends_eq, Sym2.mem_iff]
          tauto
        have hdisj : Disjoint (Finset.univ.filter fun e => endL e = u)
            (Finset.univ.filter fun e => endR e = u) := by
          rw [Finset.disjoint_filter]
          intro e _ ha hb; exact hne e (ha.trans hb.symm)
        rw [h1, h2, hinc, Finset.sum_union hdisj]
        simp only [Ms, ← Finset.sum_div, Finset.sum_add_distrib]
        ring
      rw [hsplit]
      linarith [hYi.toFrac.left_le u, hYi.toFrac.right_le u]
    · dsimp only [Ms]
      rcases hYi.zero_or_one (e, false) with h0 | h1
      · rcases hYi.zero_or_one (e, true) with h0' | h1'
        · rw [h0, h0']; norm_num
        · rw [h0, h1']; norm_num
      · rcases hYi.zero_or_one (e, true) with h0' | h1'
        · rw [h1, h0']; norm_num
        · rw [h1, h1']; norm_num
  · intro e
    have h0 := hY_eq (e, false)
    have h1 := hY_eq (e, true)
    dsimp only [y] at h0 h1
    have hsum : ∑ i, lam i * Ms i e =
        ((∑ i, lam i * Y i (e, false)) + (∑ i, lam i * Y i (e, true))) / 2 := by
      simp only [Ms, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hsum, ← h0, ← h1]
    ring

/-- Monotonicity of worst preference valuation along positive convex combinations
(`main.tex:359-360`): if `M = ∑ λ_i M_i` (`λ_i > 0, ∑ λ_i = 1`), then `p_w(M) ≤ p_w(M_i)`. -/
theorem worstPref_le_of_convexComb (I : RoommatesInstance V E)
    {k : ℕ} {lam : Fin k → ℝ} {Ms : Fin k → E → ℝ} {M : E → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hMs : ∀ i, IsFractionalMatching I.graph (Ms i))
    (hM_eq : ∀ e, M e = ∑ i, lam i * Ms i e)
    (hM : IsFractionalMatching I.graph M) (i : Fin k) (w : V) :
    I.worstPref M w ≤ I.worstPref (Ms i) w := by
  have hload_eq : vertexLoad I.graph M w = ∑ j, lam j * vertexLoad I.graph (Ms j) w := by
    simp only [vertexLoad_eq, hM_eq, Finset.mul_sum]
    exact Finset.sum_comm
  by_cases hsat_i : IsSaturated I.graph (Ms i) w
  · rw [I.worstPref_of_saturated (hMs i) hsat_i]
    obtain ⟨e, he, he_pos, he_val⟩ := I.exists_pos_edge_worstPref (hMs i) hsat_i
    rw [← I.worstPref_of_saturated (hMs i) hsat_i, ← he_val]
    have hMe_pos : 0 < M e := by
      rw [hM_eq e]
      have hterm : 0 < lam i * Ms i e := mul_pos (hlam_pos i) he_pos
      have hle : lam i * Ms i e ≤ ∑ j, lam j * Ms j e :=
        Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hlam_pos j)) ((hMs j).nonneg e))
          (Finset.mem_univ i)
      linarith
    exact I.worstPref_le_of_pos hM he hMe_pos
  · have hunsat_i : IsUnsaturated I.graph (Ms i) w :=
      ((hMs i).isUnsaturated_iff_not_isSaturated w).mpr hsat_i
    have hunsat_M : IsUnsaturated I.graph M w := by
      rw [isUnsaturated_iff, hload_eq]
      have hlt_i : lam i * vertexLoad I.graph (Ms i) w < lam i * 1 :=
        mul_lt_mul_of_pos_left ((isUnsaturated_iff _ _ _).mp hunsat_i) (hlam_pos i)
      have hle_all : ∀ j ∈ (Finset.univ : Finset (Fin k)),
          lam j * vertexLoad I.graph (Ms j) w ≤ lam j * 1 := fun j _ =>
        mul_le_mul_of_nonneg_left ((hMs j).vertexLoad_le_one w) (le_of_lt (hlam_pos j))
      have hsum_lt := Finset.sum_lt_sum hle_all ⟨i, Finset.mem_univ i, hlt_i⟩
      simpa [hlam_sum] using hsum_lt
    rw [I.worstPref_of_unsaturated hM hunsat_M, I.worstPref_of_unsaturated (hMs i) hunsat_i]

/-- Every component half-matching in a positive convex decomposition of a `γ`-stable
fractional-matching is itself `γ`-stable (`main.tex:359-361`). -/
theorem isGammaStable_of_convexComb (I : GammaRoommatesInstance V E)
    {k : ℕ} {lam : Fin k → ℝ} {Ms : Fin k → E → ℝ} {M : E → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hMs : ∀ i, IsFractionalMatching I.graph (Ms i))
    (hM_eq : ∀ e, M e = ∑ i, lam i * Ms i e)
    (hM : I.IsGammaStable M) (i : Fin k) :
    I.IsGammaStable (Ms i) := by
  refine ⟨hMs i, fun e hblock => ?_⟩
  obtain ⟨u, w, hlink, hu, hw⟩ := (I.isGammaBlocking_iff (Ms i) e).mp hblock
  have hpu := worstPref_le_of_convexComb I.toRoommatesInstance hlam_pos hlam_sum hMs hM_eq
    hM.toFractional i u
  have hpw := worstPref_le_of_convexComb I.toRoommatesInstance hlam_pos hlam_sum hMs hM_eq
    hM.toFractional i w
  exact hM.no_gammaBlocking e
    ((I.isGammaBlocking_iff M e).mpr ⟨u, w, hlink, by linarith, by linarith⟩)

/-- Every component half-matching in a positive convex decomposition of a weakly stable
fractional-matching is itself weakly stable. -/
theorem isWeaklyStable_of_convexComb (I : RoommatesInstance V E)
    {k : ℕ} {lam : Fin k → ℝ} {Ms : Fin k → E → ℝ} {M : E → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hMs : ∀ i, IsFractionalMatching I.graph (Ms i))
    (hM_eq : ∀ e, M e = ∑ i, lam i * Ms i e)
    (hM : I.IsWeaklyStable M) (i : Fin k) :
    I.IsWeaklyStable (Ms i) := by
  refine ⟨hMs i, fun e hblock => ?_⟩
  obtain ⟨_, u, w, hlink, hu, hw⟩ := (I.isBlockingEdge_iff (Ms i) e).mp hblock
  have hpu := worstPref_le_of_convexComb I hlam_pos hlam_sum hMs hM_eq hM.toFractional i u
  have hpw := worstPref_le_of_convexComb I hlam_pos hlam_sum hMs hM_eq hM.toFractional i w
  have hMe_lt : M e < 1 := by
    by_contra hge
    have heq : M e = 1 := le_antisymm (hM.toFractional.le_one e) (not_lt.mp hge)
    have hwp := I.worstPref_eq_of_edge_eq_one hM.toFractional (inc_left_of_isLink hlink) heq
    linarith
  exact hM.no_blocking e
    ((I.isBlockingEdge_iff M e).mpr ⟨hMe_lt, u, w, hlink, by linarith, by linarith⟩)

/-- For any `γ`-stable fractional-matching `M`, there is a `γ`-stable half-matching of at least
the same size (`main.tex:357-363`). -/
theorem exists_halfMatching_gammaStable_ge [Finite V] (I : GammaRoommatesInstance V E)
    {M : E → ℝ} (hM : I.IsGammaStable M) :
    ∃ H : E → ℝ, IsHalfMatching I.graph H ∧ I.IsGammaStable H ∧
      matchingSize M ≤ matchingSize H := by
  obtain ⟨k, lam, Ms, hlam_pos, hlam_sum, hMs_half, hM_eq⟩ :=
    exists_convexComb_halfMatchings I.loopless hM.toFractional
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0; simp at hlam_sum
  have hsize_eq : matchingSize M = ∑ i, lam i * matchingSize (Ms i) := by
    simp only [matchingSize_eq, hM_eq, Finset.mul_sum]
    exact Finset.sum_comm
  by_contra hall
  push Not at hall
  have hlt_all : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      lam i * matchingSize (Ms i) < lam i * matchingSize M := by
    intro i _
    have hgi := isGammaStable_of_convexComb I hlam_pos hlam_sum
      (fun j => (hMs_half j).toFractional) hM_eq hM i
    exact mul_lt_mul_of_pos_left (hall (Ms i) (hMs_half i) hgi) (hlam_pos i)
  have hsum_lt : ∑ i, lam i * matchingSize (Ms i) < ∑ i, lam i * matchingSize M :=
    Finset.sum_lt_sum (fun i hi => le_of_lt (hlt_all i hi))
      ⟨⟨0, hk_pos⟩, Finset.mem_univ _, hlt_all ⟨0, hk_pos⟩ (Finset.mem_univ _)⟩
  rw [← Finset.sum_mul, hlam_sum, one_mul, ← hsize_eq] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- For any weakly stable fractional-matching `M`, there is a weakly stable half-matching of at
least the same size. -/
theorem exists_halfMatching_weaklyStable_ge [Finite V] (I : RoommatesInstance V E)
    {M : E → ℝ} (hM : I.IsWeaklyStable M) :
    ∃ H : E → ℝ, IsHalfMatching I.graph H ∧ I.IsWeaklyStable H ∧
      matchingSize M ≤ matchingSize H := by
  obtain ⟨k, lam, Ms, hlam_pos, hlam_sum, hMs_half, hM_eq⟩ :=
    exists_convexComb_halfMatchings I.loopless hM.toFractional
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0; simp at hlam_sum
  have hsize_eq : matchingSize M = ∑ i, lam i * matchingSize (Ms i) := by
    simp only [matchingSize_eq, hM_eq, Finset.mul_sum]
    exact Finset.sum_comm
  by_contra hall
  push Not at hall
  have hlt_all : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      lam i * matchingSize (Ms i) < lam i * matchingSize M := by
    intro i _
    have hwi := isWeaklyStable_of_convexComb I hlam_pos hlam_sum
      (fun j => (hMs_half j).toFractional) hM_eq hM i
    exact mul_lt_mul_of_pos_left (hall (Ms i) (hMs_half i) hwi) (hlam_pos i)
  have hsum_lt : ∑ i, lam i * matchingSize (Ms i) < ∑ i, lam i * matchingSize M :=
    Finset.sum_lt_sum (fun i hi => le_of_lt (hlt_all i hi))
      ⟨⟨0, hk_pos⟩, Finset.mem_univ _, hlt_all ⟨0, hk_pos⟩ (Finset.mem_univ _)⟩
  rw [← Finset.sum_mul, hlam_sum, one_mul, ← hsize_eq] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- **Lemma 1 (`main.tex:353-355`)**: Assuming at least one `γ`-stable fractional-matching exists
(which Theorem 1 establishes unconditionally), there always exists a half-integral optimal
solution to `Max-γ-fSRTI`. -/
theorem lemma1_exists_optimal_halfMatching_gammaStable [Finite V] (I : GammaRoommatesInstance V E)
    (hex : ∃ M, I.IsGammaStable M) :
    ∃ H : E → ℝ, IsHalfMatching I.graph H ∧ I.IsGammaStable H ∧
      ∀ N, I.IsGammaStable N → matchingSize N ≤ matchingSize H := by
  classical
  let toHalf : (E → Fin 3) → (E → ℝ) := fun f e =>
    match f e with
    | 0 => 0
    | 1 => 1 / 2
    | 2 => 1
  let valid : Finset (E → Fin 3) :=
    Finset.univ.filter fun f => IsHalfMatching I.graph (toHalf f) ∧ I.IsGammaStable (toHalf f)
  have hvalid_ne : valid.Nonempty := by
    obtain ⟨M, hM⟩ := hex
    obtain ⟨H, hH_half, hH_stab, _⟩ := exists_halfMatching_gammaStable_ge I hM
    let f : E → Fin 3 := fun e => if H e = 0 then 0 else if H e = 1 / 2 then 1 else 2
    have hf_eq : toHalf f = H := by
      funext e
      rcases hH_half.half_integral e with h | h | h
      · simp [toHalf, f, h]
      · simp [toHalf, f, h]
      · simp [toHalf, f, h]
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_, ?_⟩⟩ <;> rwa [hf_eq]
  obtain ⟨f_opt, hf_opt_mem, hf_opt_max⟩ :=
    Finset.exists_max_image valid (fun f => matchingSize (toHalf f)) hvalid_ne
  have hf_opt_prop := (Finset.mem_filter.mp hf_opt_mem).2
  refine ⟨toHalf f_opt, hf_opt_prop.1, hf_opt_prop.2, fun N hN => ?_⟩
  obtain ⟨H, hH_half, hH_stab, hNH⟩ := exists_halfMatching_gammaStable_ge I hN
  let f : E → Fin 3 := fun e => if H e = 0 then 0 else if H e = 1 / 2 then 1 else 2
  have hf_eq : toHalf f = H := by
    funext e
    rcases hH_half.half_integral e with h | h | h
    · simp [toHalf, f, h]
    · simp [toHalf, f, h]
    · simp [toHalf, f, h]
  have hf_mem : f ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ f, by rwa [hf_eq],
    by rwa [hf_eq]⟩
  calc
    matchingSize N ≤ matchingSize H := hNH
    _ = matchingSize (toHalf f) := by rw [hf_eq]
    _ ≤ matchingSize (toHalf f_opt) := hf_opt_max f hf_mem

/-- Analogous existence of a half-integral optimal solution to `Max-fSRTI` (weak stability). -/
theorem exists_optimal_halfMatching_weaklyStable [Finite V] (I : RoommatesInstance V E)
    (hex : ∃ M, I.IsWeaklyStable M) :
    ∃ H : E → ℝ, IsHalfMatching I.graph H ∧ I.IsWeaklyStable H ∧
      ∀ N, I.IsWeaklyStable N → matchingSize N ≤ matchingSize H := by
  classical
  let toHalf : (E → Fin 3) → (E → ℝ) := fun f e =>
    match f e with
    | 0 => 0
    | 1 => 1 / 2
    | 2 => 1
  let valid : Finset (E → Fin 3) :=
    Finset.univ.filter fun f => IsHalfMatching I.graph (toHalf f) ∧ I.IsWeaklyStable (toHalf f)
  have hvalid_ne : valid.Nonempty := by
    obtain ⟨M, hM⟩ := hex
    obtain ⟨H, hH_half, hH_stab, _⟩ := exists_halfMatching_weaklyStable_ge I hM
    let f : E → Fin 3 := fun e => if H e = 0 then 0 else if H e = 1 / 2 then 1 else 2
    have hf_eq : toHalf f = H := by
      funext e
      rcases hH_half.half_integral e with h | h | h
      · simp [toHalf, f, h]
      · simp [toHalf, f, h]
      · simp [toHalf, f, h]
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_, ?_⟩⟩ <;> rwa [hf_eq]
  obtain ⟨f_opt, hf_opt_mem, hf_opt_max⟩ :=
    Finset.exists_max_image valid (fun f => matchingSize (toHalf f)) hvalid_ne
  have hf_opt_prop := (Finset.mem_filter.mp hf_opt_mem).2
  refine ⟨toHalf f_opt, hf_opt_prop.1, hf_opt_prop.2, fun N hN => ?_⟩
  obtain ⟨H, hH_half, hH_stab, hNH⟩ := exists_halfMatching_weaklyStable_ge I hN
  let f : E → Fin 3 := fun e => if H e = 0 then 0 else if H e = 1 / 2 then 1 else 2
  have hf_eq : toHalf f = H := by
    funext e
    rcases hH_half.half_integral e with h | h | h
    · simp [toHalf, f, h]
    · simp [toHalf, f, h]
    · simp [toHalf, f, h]
  have hf_mem : f ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ f, by rwa [hf_eq],
    by rwa [hf_eq]⟩
  calc
    matchingSize N ≤ matchingSize H := hNH
    _ = matchingSize (toHalf f) := by rw [hf_eq]
    _ ≤ matchingSize (toHalf f_opt) := hf_opt_max f hf_mem

/-- If a critical fractional-matching exists for `(G, C)`, then a critical half-matching exists
(used in Theorem 4 Claim 1, `main.tex:612`). -/
theorem exists_halfMatching_critical [Finite V] {G : Multigraph V E} (hG : G.IsLoopless)
    {C : Finset V} {M : E → ℝ} (hM : IsCriticalMatching G C M) :
    ∃ H : E → ℝ, IsHalfMatching G H ∧ IsCriticalMatching G C H := by
  obtain ⟨k, lam, Ms, hlam_pos, hlam_sum, hMs_half, hM_eq⟩ :=
    exists_convexComb_halfMatchings hG hM.toFractional
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0; simp at hlam_sum
  let i₀ : Fin k := ⟨0, hk_pos⟩
  refine ⟨Ms i₀, hMs_half i₀, (hMs_half i₀).toFractional, fun w hwC => ?_⟩
  rw [isSaturated_iff]
  have hload_eq : vertexLoad G M w = ∑ j, lam j * vertexLoad G (Ms j) w := by
    simp only [vertexLoad_eq, hM_eq, Finset.mul_sum]
    exact Finset.sum_comm
  have hsatM : vertexLoad G M w = 1 := (isSaturated_iff G M w).mp (hM.saturates w hwC)
  by_contra hne
  have hlt_i : vertexLoad G (Ms i₀) w < 1 :=
    lt_of_le_of_ne ((hMs_half i₀).toFractional.vertexLoad_le_one w) hne
  have hle_all : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      lam j * vertexLoad G (Ms j) w ≤ lam j * 1 := fun j _ =>
    mul_le_mul_of_nonneg_left ((hMs_half j).toFractional.vertexLoad_le_one w)
      (le_of_lt (hlam_pos j))
  have hsum_lt := Finset.sum_lt_sum hle_all
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hlt_i (hlam_pos i₀)⟩
  simp only [mul_one, hlam_sum, ← hload_eq] at hsum_lt
  linarith

end BalinskiAndLemma1

end Papers.arxiv_2409_16173
