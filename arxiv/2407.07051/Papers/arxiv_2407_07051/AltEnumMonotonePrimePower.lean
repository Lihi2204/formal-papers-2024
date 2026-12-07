module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.GraphPoly
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Enumerator Bounds for Monotone Graph Properties on Prime Powers (Section 4.2)

This module formalizes Section 4.2 of Curticapean and Neuen (`arXiv:2407.07051v3`):

* **Lemma 4.11 (`lem:alternating-enumerator-monotone-prime-power`)**: Monotone non-trivial
  `p^ℓ`-vertex graph properties over `ZMod p` have a nonzero alternating enumerator on a graph
  containing `K_{p^(ℓ-1), p^(ℓ-1)}`.
* **Theorem 4.7 (`thm:alternating-enumerator-monotone`)**: Extension from prime powers to all
  `k ≥ 1`, yielding `K_{ℓ, ℓ}` with `ℓ > k / p^2` over `ZMod p` (and `ℓ > k / 4` in characteristic
  `0`).
-/

public section

namespace Papers.arxiv_2407_07051

open Finset SimpleGraph Cslib.BitString
open scoped BigOperators

/-! ### Section 4.2: Monotone Graph Properties (`thm:alternating-enumerator-monotone`) -/

section MonotoneProperties

/-- A monotone non-`k`-trivial graph property takes value `1` on `⊥` and `0` on `⊤`. -/
theorem monotone_bot_one_top_zero {R : Type*} [Zero R] [One R] {k : ℕ}
    {Φ : GraphInvariant R} (hprop : Φ.IsGraphProperty) (hmono : Φ.IsMonotonePropOn k)
    (hnt : ¬Φ.IsKTrivial k) :
    Φ.toFun k ⊥ = 1 ∧ Φ.toFun k ⊤ = 0 := by
  rw [GraphInvariant.isGraphProperty_iff] at hprop
  rw [GraphInvariant.isMonotonePropOn_iff] at hmono
  obtain ⟨G₁, G₂, hne⟩ := GraphInvariant.not_isKTrivial_iff.mp hnt
  have hbot : Φ.toFun k ⊥ = 1 := by
    rcases hprop k G₁ with h1 | h1
    · rcases hprop k G₂ with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · exact hmono G₂ ⊥ bot_le h2
    · exact hmono G₁ ⊥ bot_le h1
  have htop : Φ.toFun k ⊤ = 0 := by
    rcases hprop k ⊤ with h0 | h1
    · exact h0
    · exfalso
      exact hnt (GraphInvariant.isKTrivial_iff.mpr ⟨1, fun G => hmono ⊤ G le_top h1⟩)
  exact ⟨hbot, htop⟩

/-- Find a transition index `i < n` in a `{0, 1}`-valued sequence starting at `1` and ending at
`0` (when `1 ≠ 0`). -/
private theorem exists_transition_ne {R : Type*} [Zero R] [One R] (h01ne : (1 : R) ≠ 0)
    (n : ℕ) (f : ℕ → R) (h01 : ∀ i ≤ n, f i = 0 ∨ f i = 1) (h0 : f 0 = 1) (hn : f n = 0) :
    ∃ i < n, f i = 1 ∧ f (i + 1) = 0 := by
  induction n with
  | zero => exact (h01ne (h0.symm.trans hn)).elim
  | succ m ih =>
    rcases h01 m (Nat.le_succ m) with hm0 | hm1
    · obtain ⟨i, hi, h1, h2⟩ := ih (fun j hj => h01 j (hj.trans (Nat.le_succ m))) hm0
      exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
    · exact ⟨m, Nat.lt_succ_self m, hm1, hn⟩

/-- Induced edge permutation on `EdgeIdx k` from a vertex permutation `σ : Equiv.Perm (Fin k)`. -/
def edgePerm {k : ℕ} (σ : Equiv.Perm (Fin k)) : Equiv.Perm (EdgeIdx k) where
  toFun := fun ⟨e, he⟩ =>
    ⟨Sym2.map σ e, by
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
        simpa [Sym2.mk_isDiag_iff] using σ.injective.ne huv⟩
  invFun := fun ⟨e, he⟩ =>
    ⟨Sym2.map σ.symm e, by
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
        simpa [Sym2.mk_isDiag_iff] using σ.symm.injective.ne huv⟩
  left_inv := fun ⟨e, _⟩ => Subtype.ext (by
    induction e using Sym2.ind with
    | _ u v => simp)
  right_inv := fun ⟨e, _⟩ => Subtype.ext (by
    induction e using Sym2.ind with
    | _ u v => simp)

@[simp] theorem edgePerm_val {k : ℕ} (σ : Equiv.Perm (Fin k)) (e : EdgeIdx k) :
    (edgePerm σ e).1 = Sym2.map σ e.1 := by
  rfl

/-- Permuting edge bits by `edgePerm σ` produces an isomorphic graph. -/
private theorem graphOfBits_comp_edgePerm_iso {k : ℕ} (σ : Equiv.Perm (Fin k))
    (a : EdgeIdx k → Bool) :
    Nonempty (graphOfBits (fun e => a (edgePerm σ e)) ≃g graphOfBits a) := by
  refine ⟨{
    toEquiv := σ
    map_rel_iff' := by
      intro u v
      simp only [graphOfBits_adj, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro ⟨hσuv, x, hx, hax, hxσ⟩
        have huv : u ≠ v := fun h => hσuv (congrArg σ h)
        refine ⟨huv, s(u, v), by simpa [Sym2.mk_isDiag_iff] using huv, ?_, rfl⟩
        have hEq : edgePerm σ ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using huv⟩ = ⟨x, hx⟩ := by
          apply Subtype.ext
          simpa [edgePerm] using hxσ.symm
        rwa [hEq]
      · rintro ⟨huv, x, hx, hax, hxuv⟩
        refine ⟨σ.injective.ne huv, Sym2.map σ x, ?_, ?_, by rw [hxuv]; rfl⟩
        · induction x using Sym2.ind with
          | _ p q =>
            have hpq : p ≠ q := by simpa [Sym2.mk_isDiag_iff] using hx
            simpa [Sym2.mk_isDiag_iff] using σ.injective.ne hpq
        · have : edgePerm σ ⟨x, hx⟩ = ⟨Sym2.map σ x, by
              induction x using Sym2.ind with
              | _ p q =>
                have hpq : p ≠ q := by simpa [Sym2.mk_isDiag_iff] using hx
                simpa [Sym2.mk_isDiag_iff] using σ.injective.ne hpq⟩ := rfl
          rwa [← this] }⟩

/-- Every vertex permutation induces an automorphism of `graphBoolFun Φ k`. -/
private theorem isBoolFunAut_edgePerm {R : Type*} (Φ : GraphInvariant R) {k : ℕ}
    (σ : Equiv.Perm (Fin k)) :
    IsBoolFunAut (graphBoolFun Φ k) (edgePerm σ) := by
  rw [isBoolFunAut_iff]
  intro a
  rw [graphBoolFun_apply, graphBoolFun_apply]
  exact Φ.map_iso (graphOfBits_comp_edgePerm_iso σ a)

/-- If a vertex permutation `σ ∈ Aut(H*)` maps a subset `J ⊆ E(K_k)` to itself, then `edgePerm σ`
restricts to an automorphism of the restricted Boolean function `(f_Φ)_{J | bits(H*)}`. -/
theorem isBoolFunAut_restrict_of_graphAut {R : Type*} (Φ : GraphInvariant R) {k : ℕ}
    (Hstar : SimpleGraph (Fin k)) [DecidableRel Hstar.Adj]
    (J : Finset (EdgeIdx k)) (σ : Equiv.Perm (Fin k))
    (hσH : ∀ u v, Hstar.Adj (σ u) (σ v) ↔ Hstar.Adj u v)
    (hσJ : ∀ e : EdgeIdx k, edgePerm σ e ∈ J ↔ e ∈ J) :
    let πJ : Equiv.Perm {e : EdgeIdx k // e ∈ J} :=
      { toFun := fun ⟨e, he⟩ => ⟨edgePerm σ e, (hσJ e).mpr he⟩
        invFun := fun ⟨e, he⟩ =>
          ⟨(edgePerm σ).symm e, by
            have := (hσJ ((edgePerm σ).symm e)).mp (by simpa using he)
            exact this⟩
        left_inv := fun ⟨e, _⟩ => Subtype.ext ((edgePerm σ).symm_apply_apply e)
        right_inv := fun ⟨e, _⟩ => Subtype.ext ((edgePerm σ).apply_symm_apply e) }
    IsBoolFunAut
      (restrictFun (graphBoolFun Φ k) J (bitsOfGraph Hstar)) πJ := by
  intro πJ
  rw [isBoolFunAut_iff]
  intro x
  rw [restrictFun_apply, restrictFun_apply]
  have hbits : ∀ e : EdgeIdx k,
      (if h : e ∈ J then x (πJ ⟨e, h⟩) else bitsOfGraph Hstar e) =
        (if h : edgePerm σ e ∈ J then x ⟨edgePerm σ e, h⟩
          else bitsOfGraph Hstar (edgePerm σ e)) := by
    intro e
    by_cases he : e ∈ J
    · have he' : edgePerm σ e ∈ J := (hσJ e).mpr he
      simp [he, he', πJ]
    · have he' : edgePerm σ e ∉ J := fun h => he ((hσJ e).mp h)
      simp only [he, he', ↓reduceDIte]
      rcases e with ⟨e', he'diag⟩
      induction e' using Sym2.ind with
      | _ u v =>
        simp only [bitsOfGraph_apply, edgePerm, Equiv.coe_fn_mk, Sym2.map_mk,
          SimpleGraph.mem_edgeSet]
        exact decide_eq_decide.mpr (hσH u v).symm
  have hfun : (fun e : EdgeIdx k =>
        if h : e ∈ J then x (πJ ⟨e, h⟩) else bitsOfGraph Hstar e) =
      (fun e' => if h : e' ∈ J then x ⟨e', h⟩ else bitsOfGraph Hstar e') ∘ edgePerm σ :=
    funext hbits
  change graphBoolFun Φ k (fun e : EdgeIdx k =>
        if h : e ∈ J then x (πJ ⟨e, h⟩) else bitsOfGraph Hstar e) = _
  rw [hfun]
  exact (isBoolFunAut_iff.mp (isBoolFunAut_edgePerm Φ σ)) _

/-- **Lemma 4.11 (`lem:alternating-enumerator-monotone-prime-power`)**:
Let `p` be prime, `ℓ ≥ 1`, `k = p^ℓ`, and `Φ` a `k`-vertex graph property over `ZMod p` that is
monotone and not `k`-trivial. Then there is a `k`-vertex graph `H` such that `Φ↓(H) ≠ 0` (mod `p`)
and `K_{p^(ℓ-1), p^(ℓ-1)}` is a subgraph of `H`. -/
theorem alternating_enumerator_monotone_prime_power {p ℓ : ℕ} [hp : Fact p.Prime] (hℓ : 1 ≤ ℓ)
    (Φ : GraphInvariant (ZMod p)) (hprop : Φ.IsGraphProperty)
    (hmono : Φ.IsMonotonePropOn (p ^ ℓ)) (hnt : ¬Φ.IsKTrivial (p ^ ℓ)) :
    ∃ H : SimpleGraph (Fin (p ^ ℓ)),
      Φ.altEnum H ≠ 0 ∧
        HasSubgraphCopy (completeBipartiteGraph (p ^ (ℓ - 1)) (p ^ (ℓ - 1))) H := by
  classical
  have hp_pos : 0 < p := hp.out.pos
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  have h01ne : (1 : ZMod p) ≠ 0 := one_ne_zero
  obtain ⟨hbot, htop⟩ := monotone_bot_one_top_zero hprop hmono hnt
  -- Step 1: Nested clique-cluster graphs `F i` (`0 ≤ i ≤ ℓ`).
  let F (i : ℕ) : SimpleGraph (Fin (p ^ ℓ)) :=
    { Adj := fun a b => a ≠ b ∧ a.1 / p ^ i = b.1 / p ^ i
      symm := ⟨fun _ _ ⟨hne, hdiv⟩ => ⟨hne.symm, hdiv.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hF0 : F 0 = ⊥ := by
    ext a b
    simp only [F, pow_zero, Nat.div_one, bot_adj, iff_false, not_and]
    intro hne hdiv
    exact hne (Fin.ext hdiv)
  have hFℓ : F ℓ = ⊤ := by
    ext a b
    simp only [F, top_adj, and_iff_left_iff_imp]
    intro _
    rw [Nat.div_eq_of_lt a.2, Nat.div_eq_of_lt b.2]
  obtain ⟨istar, histar_lt, hF_one, hF_zero⟩ :=
    exists_transition_ne h01ne ℓ (fun i => Φ.toFun (p ^ ℓ) (F i))
      (fun i _ => (GraphInvariant.isGraphProperty_iff.mp hprop) (p ^ ℓ) (F i))
      (by rw [hF0]; exact hbot) (by rw [hFℓ]; exact htop)
  -- Step 2: Coordinate decompositions with `A = p^istar`, `B = p^(ℓ - 1 - istar)`.
  let A : ℕ := p ^ istar
  let B : ℕ := p ^ (ℓ - 1 - istar)
  have hA_pos : 0 < A := pow_pos hp_pos _
  have hB_pos : 0 < B := pow_pos hp_pos _
  have hBA : B * A = p ^ (ℓ - 1) := by
    dsimp [A, B]
    rw [← pow_add]
    congr 1
    omega
  have hpA : p * A = p ^ (istar + 1) := by
    dsimp [A]; rw [pow_succ']
  have hpBA : p * B * A = p ^ ℓ := by
    rw [mul_assoc, hBA, ← pow_succ']
    congr 1
    omega
  have hBpA : B * p * A = p ^ ℓ := by
    rw [mul_comm B p]; exact hpBA
  -- Equivalence `e1 : Fin (p^ℓ) ≃ (Fin B × Fin p) × Fin A` (`(q, v, r)` for `F (istar + 1)`).
  let e1 : Fin (p ^ ℓ) ≃ (Fin B × Fin p) × Fin A :=
    { toFun := fun x =>
        ((⟨x.1 / (p * A), Nat.div_lt_of_lt_mul (by
            have hx : x.1 < p ^ ℓ := x.2
            have hmul : p * A * B = p ^ ℓ := by
              rw [mul_comm (p * A) B, ← mul_assoc]; exact hBpA
            omega)⟩,
          ⟨(x.1 % (p * A)) / A, Nat.div_lt_of_lt_mul (by
            have := Nat.mod_lt x.1 (mul_pos hp_pos hA_pos)
            linarith)⟩),
         ⟨x.1 % A, Nat.mod_lt x.1 hA_pos⟩)
      invFun := fun ⟨⟨q, v⟩, r⟩ =>
        ⟨q.1 * (p * A) + (v.1 * A + r.1), by
          have h1 : q.1 + 1 ≤ B := q.2
          have h2 : v.1 + 1 ≤ p := v.2
          have h3 : r.1 < A := r.2
          have hvr : v.1 * A + r.1 < p * A := by nlinarith
          have hqle : (q.1 + 1) * (p * A) ≤ B * (p * A) := Nat.mul_le_mul_right _ h1
          have hmul : B * (p * A) = p ^ ℓ := by rw [← mul_assoc]; exact hBpA
          linarith⟩
      left_inv := fun x => Fin.ext (by
        dsimp only
        have h1 : x.1 / (p * A) * (p * A) + x.1 % (p * A) = x.1 := by
          rw [mul_comm]; exact Nat.div_add_mod x.1 (p * A)
        have h2 : (x.1 % (p * A)) / A * A + (x.1 % (p * A)) % A = x.1 % (p * A) := by
          rw [mul_comm]; exact Nat.div_add_mod (x.1 % (p * A)) A
        have h3 : (x.1 % (p * A)) % A = x.1 % A := Nat.mod_mod_of_dvd x.1 (dvd_mul_left A p)
        omega)
      right_inv := fun ⟨⟨q, v⟩, r⟩ => by
        have hvr : v.1 * A + r.1 < p * A := by
          have h2 : v.1 + 1 ≤ p := v.2
          have h3 : r.1 < A := r.2
          nlinarith
        have hdiv1 : (q.1 * (p * A) + (v.1 * A + r.1)) / (p * A) = q.1 := by
          rw [mul_comm q.1 (p * A), Nat.mul_add_div (mul_pos hp_pos hA_pos),
            Nat.div_eq_of_lt hvr, add_zero]
        have hmod1 : (q.1 * (p * A) + (v.1 * A + r.1)) % (p * A) = v.1 * A + r.1 := by
          rw [mul_comm q.1 (p * A), Nat.mul_add_mod, Nat.mod_eq_of_lt hvr]
        have hdiv2 : (v.1 * A + r.1) / A = v.1 := by
          rw [mul_comm v.1 A, Nat.mul_add_div hA_pos, Nat.div_eq_of_lt r.2, add_zero]
        have hmod2 : (q.1 * (p * A) + (v.1 * A + r.1)) % A = r.1 := by
          have hrew : q.1 * (p * A) + (v.1 * A + r.1) = A * (q.1 * p + v.1) + r.1 := by ring
          rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
        apply Prod.ext
        · apply Prod.ext
          · exact Fin.ext hdiv1
          · exact Fin.ext (by dsimp only; rw [hmod1, hdiv2])
        · exact Fin.ext hmod2 }
  -- Equivalence `e2 : Fin (p^ℓ) ≃ (Fin p × Fin B) × Fin A` (`(v, q, r)` for `A_v` blocks).
  let e2 : Fin (p ^ ℓ) ≃ (Fin p × Fin B) × Fin A :=
    { toFun := fun x =>
        ((⟨x.1 / (B * A), Nat.div_lt_of_lt_mul (by
            have hx : x.1 < p ^ ℓ := x.2
            have hmul : B * A * p = p ^ ℓ := by
              rw [mul_comm (B * A) p, ← mul_assoc]; exact hpBA
            omega)⟩,
          ⟨(x.1 % (B * A)) / A, Nat.div_lt_of_lt_mul (by
            have := Nat.mod_lt x.1 (mul_pos hB_pos hA_pos)
            linarith)⟩),
         ⟨x.1 % A, Nat.mod_lt x.1 hA_pos⟩)
      invFun := fun ⟨⟨v, q⟩, r⟩ =>
        ⟨v.1 * (B * A) + (q.1 * A + r.1), by
          have h1 : v.1 + 1 ≤ p := v.2
          have h2 : q.1 + 1 ≤ B := q.2
          have h3 : r.1 < A := r.2
          have hqr : q.1 * A + r.1 < B * A := by nlinarith
          have hvle : (v.1 + 1) * (B * A) ≤ p * (B * A) := Nat.mul_le_mul_right _ h1
          have hmul : p * (B * A) = p ^ ℓ := by rw [← mul_assoc]; exact hpBA
          linarith⟩
      left_inv := fun x => Fin.ext (by
        dsimp only
        have h1 : x.1 / (B * A) * (B * A) + x.1 % (B * A) = x.1 := by
          rw [mul_comm]; exact Nat.div_add_mod x.1 (B * A)
        have h2 : (x.1 % (B * A)) / A * A + (x.1 % (B * A)) % A = x.1 % (B * A) := by
          rw [mul_comm]; exact Nat.div_add_mod (x.1 % (B * A)) A
        have h3 : (x.1 % (B * A)) % A = x.1 % A := Nat.mod_mod_of_dvd x.1 (dvd_mul_left A B)
        omega)
      right_inv := fun ⟨⟨v, q⟩, r⟩ => by
        have hqr : q.1 * A + r.1 < B * A := by
          have h2 : q.1 + 1 ≤ B := q.2
          have h3 : r.1 < A := r.2
          nlinarith
        have hdiv1 : (v.1 * (B * A) + (q.1 * A + r.1)) / (B * A) = v.1 := by
          rw [mul_comm v.1 (B * A), Nat.mul_add_div (mul_pos hB_pos hA_pos),
            Nat.div_eq_of_lt hqr, add_zero]
        have hmod1 : (v.1 * (B * A) + (q.1 * A + r.1)) % (B * A) = q.1 * A + r.1 := by
          rw [mul_comm v.1 (B * A), Nat.mul_add_mod, Nat.mod_eq_of_lt hqr]
        have hdiv2 : (q.1 * A + r.1) / A = q.1 := by
          rw [mul_comm q.1 A, Nat.mul_add_div hA_pos, Nat.div_eq_of_lt r.2, add_zero]
        have hmod2 : (v.1 * (B * A) + (q.1 * A + r.1)) % A = r.1 := by
          have hrew : v.1 * (B * A) + (q.1 * A + r.1) = A * (v.1 * B + q.1) + r.1 := by ring
          rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
        apply Prod.ext
        · apply Prod.ext
          · exact Fin.ext hdiv1
          · exact Fin.ext (by dsimp only; rw [hmod1, hdiv2])
        · exact Fin.ext hmod2 }
  have he2_val (y : Fin (p ^ ℓ)) :
      y.1 = (e2 y).1.1.1 * (B * A) + ((e2 y).1.2.1 * A + (e2 y).2.1) := by
    simpa [e2] using (congrArg Fin.val (e2.symm_apply_apply y)).symm
  have he1_div (x : Fin (p ^ ℓ)) : x.1 / p ^ (istar + 1) = (e1 x).1.1.1 := by
    rw [← hpA]; rfl
  have he2_div_block (y : Fin (p ^ ℓ)) : y.1 / p ^ (ℓ - 1) = (e2 y).1.1.1 := by
    rw [← hBA]; rfl
  have he2_div_clique (y : Fin (p ^ ℓ)) :
      y.1 / p ^ istar = (e2 y).1.1.1 * B + (e2 y).1.2.1 := by
    change y.1 / A = _
    have hval : y.1 = A * ((e2 y).1.1.1 * B + (e2 y).1.2.1) + (e2 y).2.1 := by
      have := he2_val y; linarith
    rw [hval, Nat.mul_add_div hA_pos, Nat.div_eq_of_lt (e2 y).2.2, add_zero]
  -- Step 3: Block-biclique sequence `Hseq 0, ..., Hseq m` where `m = p.choose 2`.
  let block (y : Fin (p ^ ℓ)) : Fin p := (e2 y).1.1
  let m : ℕ := p.choose 2
  let edgeEnum : Fin m ≃ EdgeIdx p :=
    (Fintype.equivFinOfCardEq (card_edgeIdx p)).symm
  let Hseq (j : ℕ) : SimpleGraph (Fin (p ^ ℓ)) :=
    { Adj := fun a b =>
        (F istar).Adj a b ∨
          (block a ≠ block b ∧
            ∃ r : Fin m, r.1 < j ∧ (edgeEnum r).1 = s(block a, block b))
      symm := ⟨by
        intro a b hab
        rcases hab with hF | ⟨hne, r, hr, heq⟩
        · exact Or.inl hF.symm
        · exact Or.inr ⟨hne.symm, r, hr, by rw [Sym2.eq_swap]; exact heq⟩⟩
      loopless := ⟨by
        intro a ha
        rcases ha with hF | ⟨hne, _⟩
        · exact hF.1 rfl
        · exact hne rfl⟩ }
  have hHseq0 : Hseq 0 = F istar := by
    ext a b
    simp [Hseq]
  have hHseqm_zero : Φ.toFun (p ^ ℓ) (Hseq m) = 0 := by
    -- Embed `F (istar + 1)` into `Hseq m` by swapping the `Fin B` and `Fin p` coordinates.
    let σ : Equiv.Perm (Fin (p ^ ℓ)) :=
      e1.trans ((Equiv.prodCongr (Equiv.prodComm (Fin B) (Fin p)) (Equiv.refl (Fin A))).trans
        e2.symm)
    have hsub : (F (istar + 1)).map σ.toEmbedding ≤ Hseq m := by
      intro a b hab
      rcases hab with ⟨_, x, y, hxy, rfl, rfl⟩
      have hq : (e1 x).1.1 = (e1 y).1.1 := Fin.ext (by rw [← he1_div x, ← he1_div y]; exact hxy.2)
      have hσx : e2 (σ x) = (((e1 x).1.2, (e1 x).1.1), (e1 x).2) := by
        dsimp only [σ, Equiv.trans_apply]
        rw [Equiv.apply_symm_apply]
        rfl
      have hσy : e2 (σ y) = (((e1 y).1.2, (e1 y).1.1), (e1 y).2) := by
        dsimp only [σ, Equiv.trans_apply]
        rw [Equiv.apply_symm_apply]
        rfl
      change (Hseq m).Adj (σ x) (σ y)
      by_cases hv : (e1 x).1.2 = (e1 y).1.2
      · left
        refine ⟨σ.injective.ne hxy.1, ?_⟩
        rw [he2_div_clique, he2_div_clique, hσx, hσy, hv, hq]
      · right
        have hblk : block (σ x) ≠ block (σ y) := by
          dsimp [block]; rw [hσx, hσy]; exact hv
        refine ⟨hblk, edgeEnum.symm ⟨s(block (σ x), block (σ y)),
          by simpa [Sym2.mk_isDiag_iff] using hblk⟩, (edgeEnum.symm _).2, ?_⟩
        simp
    rcases (GraphInvariant.isGraphProperty_iff.mp hprop) (p ^ ℓ) (Hseq m) with h0 | h1
    · exact h0
    · exfalso
      have h1' : Φ.toFun (p ^ ℓ) ((F (istar + 1)).map σ.toEmbedding) = 1 :=
        (GraphInvariant.isMonotonePropOn_iff.mp hmono) (Hseq m) _ hsub h1
      have hiso : F (istar + 1) ≃g (F (istar + 1)).map σ.toEmbedding := SimpleGraph.Iso.map σ _
      rw [← Φ.map_iso ⟨hiso⟩, hF_zero] at h1'
      exact h01ne h1'.symm
  obtain ⟨jstar, hjstar_lt, hH_one, hH_zero⟩ :=
    exists_transition_ne h01ne m (fun j => Φ.toFun (p ^ ℓ) (Hseq j))
      (fun j _ => (GraphInvariant.isGraphProperty_iff.mp hprop) (p ^ ℓ) (Hseq j))
      (by rw [hHseq0]; exact hF_one) hHseqm_zero
  -- Step 4: Fix the critical biclique edge `s(v₀, w₀) = edgeEnum ⟨jstar, hjstar_lt⟩`.
  let Hstar : SimpleGraph (Fin (p ^ ℓ)) := Hseq jstar
  let critEdge : EdgeIdx p := edgeEnum ⟨jstar, hjstar_lt⟩
  have hcrit : ∃ v₀ w₀ : Fin p, v₀ ≠ w₀ ∧ critEdge.1 = s(v₀, w₀) := by
    rcases critEdge with ⟨e', he'⟩
    induction e' using Sym2.ind with
    | _ v₀ w₀ =>
      exact ⟨v₀, w₀, by simpa [Sym2.mk_isDiag_iff] using he', rfl⟩
  obtain ⟨v₀, w₀, hv₀w₀, hcrit_eq⟩ := hcrit
  let J : Finset (EdgeIdx (p ^ ℓ)) :=
    Finset.univ.filter fun ed =>
      ∃ a b : Fin (p ^ ℓ), block a = v₀ ∧ block b = w₀ ∧ ed.1 = s(a, b)
  -- `|J| = p^(2*(ℓ - 1))`.
  let mkBlockVert (v : Fin p) (u : Fin (p ^ (ℓ - 1))) : Fin (p ^ ℓ) :=
    e2.symm ((v, ⟨u.1 / A, Nat.div_lt_of_lt_mul (by
        have hu : u.1 < B * A := by linarith [u.2, hBA]
        rw [mul_comm] at hu; exact hu)⟩),
      ⟨u.1 % A, Nat.mod_lt u.1 hA_pos⟩)
  have hmk_block (v : Fin p) (u : Fin (p ^ (ℓ - 1))) : block (mkBlockVert v u) = v := by
    simp [block, mkBlockVert]
  have hmk_inj (v : Fin p) : Function.Injective (mkBlockVert v) := by
    intro u₁ u₂ hEq
    have h1 := congrArg e2 hEq
    simp only [mkBlockVert, Equiv.apply_symm_apply, Prod.mk.injEq, true_and] at h1
    have hq : u₁.1 / A = u₂.1 / A := congrArg Fin.val h1.1
    have hr : u₁.1 % A = u₂.1 % A := congrArg Fin.val h1.2
    have hm1 := Nat.div_add_mod u₁.1 A
    have hm2 := Nat.div_add_mod u₂.1 A
    rw [hq, hr] at hm1
    exact Fin.ext (by linarith)
  have hJ_card : J.card = p ^ (2 * (ℓ - 1)) := by
    have hbij : J.card = (Finset.univ : Finset (Fin (p ^ (ℓ - 1)) × Fin (p ^ (ℓ - 1)))).card := by
      symm
      refine Finset.card_bij
        (fun q _ => ⟨s(mkBlockVert v₀ q.1, mkBlockVert w₀ q.2), by
          rw [Sym2.mk_isDiag_iff]
          intro hEq
          have := congrArg block hEq
          rw [hmk_block, hmk_block] at this
          exact hv₀w₀ this⟩) ?_ ?_ ?_
      · intro q _
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, mkBlockVert v₀ q.1, mkBlockVert w₀ q.2,
           hmk_block _ _, hmk_block _ _, rfl⟩
      · rintro ⟨u₁, z₁⟩ _ ⟨u₂, z₂⟩ _ hEq
        have hEq' : s(mkBlockVert v₀ u₁, mkBlockVert w₀ z₁) =
            s(mkBlockVert v₀ u₂, mkBlockVert w₀ z₂) := congrArg Subtype.val hEq
        rcases Sym2.eq_iff.mp hEq' with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (hmk_inj v₀ h1) (hmk_inj w₀ h2)
        · exfalso
          have := congrArg block h1
          rw [hmk_block, hmk_block] at this
          exact hv₀w₀ this
      · intro ed hed
        rcases (Finset.mem_filter.mp hed).2 with ⟨a, b, ha, hb, heq⟩
        let u : Fin (p ^ (ℓ - 1)) := ⟨(e2 a).1.2.1 * A + (e2 a).2.1, by
          have h1 : (e2 a).1.2.1 + 1 ≤ B := (e2 a).1.2.2
          have h2 : (e2 a).2.1 < A := (e2 a).2.2
          nlinarith⟩
        let z : Fin (p ^ (ℓ - 1)) := ⟨(e2 b).1.2.1 * A + (e2 b).2.1, by
          have h1 : (e2 b).1.2.1 + 1 ≤ B := (e2 b).1.2.2
          have h2 : (e2 b).2.1 < A := (e2 b).2.2
          nlinarith⟩
        have hma : mkBlockVert v₀ u = a := by
          apply e2.injective
          simp only [mkBlockVert, Equiv.apply_symm_apply]
          apply Prod.ext
          · apply Prod.ext
            · exact ha.symm
            · exact Fin.ext (by
                dsimp [u]
                rw [mul_comm, Nat.mul_add_div hA_pos, Nat.div_eq_of_lt (e2 a).2.2, add_zero])
          · exact Fin.ext (by
              dsimp [u]
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (e2 a).2.2])
        have hmb : mkBlockVert w₀ z = b := by
          apply e2.injective
          simp only [mkBlockVert, Equiv.apply_symm_apply]
          apply Prod.ext
          · apply Prod.ext
            · exact hb.symm
            · exact Fin.ext (by
                dsimp [z]
                rw [mul_comm, Nat.mul_add_div hA_pos, Nat.div_eq_of_lt (e2 b).2.2, add_zero])
          · exact Fin.ext (by
              dsimp [z]
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (e2 b).2.2])
        refine ⟨(u, z), Finset.mem_univ _, Subtype.ext ?_⟩
        dsimp only
        rw [hma, hmb, heq]
    rw [hbij]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [← pow_add, two_mul]
  -- Step 5: Restricted Boolean function `g = (f_Φ)_{J | bits(H*)}`.
  let g : ({e : EdgeIdx (p ^ ℓ) // e ∈ J} → Bool) → ZMod p :=
    restrictFun (graphBoolFun Φ (p ^ ℓ)) J (bitsOfGraph Hstar)
  have hg_false : g (fun _ => false) = 1 := by
    have hgraph : graphOfBits (fun e : EdgeIdx (p ^ ℓ) =>
        if _h : e ∈ J then false else bitsOfGraph Hstar e) = Hstar := by
      ext x y
      simp only [graphOfBits_adj, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro ⟨_, ed, hed, htrue, heq⟩
        by_cases hJ : ⟨ed, hed⟩ ∈ J
        · simp [hJ] at htrue
        · simp only [hJ, ↓reduceDIte, bitsOfGraph_apply, decide_eq_true_eq] at htrue
          rw [heq] at htrue
          exact htrue
      · intro hxy
        have hed : ¬s(x, y).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hxy.ne
        have hnotJ : ⟨s(x, y), hed⟩ ∉ J := by
          intro hJ
          rcases (Finset.mem_filter.mp hJ).2 with ⟨a, b, ha, hb, hab⟩
          have hblk_eq : s(block x, block y) = s(v₀, w₀) := by
            rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [ha, hb]
            · rw [ha, hb, Sym2.eq_swap]
          rcases hxy with hF | ⟨_, r, hr, hreq⟩
          · have hbx : block x = block y := by
              dsimp [block]
              apply Fin.ext
              rw [← he2_div_block x, ← he2_div_block y]
              have hdiv : x.1 / (p ^ istar * p ^ (ℓ - 1 - istar)) =
                  y.1 / (p ^ istar * p ^ (ℓ - 1 - istar)) := by
                rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hF.2]
              have hpow : p ^ istar * p ^ (ℓ - 1 - istar) = p ^ (ℓ - 1) := by
                rw [← pow_add]; congr 1; omega
              rwa [hpow] at hdiv
            rw [hbx] at hblk_eq
            rcases Sym2.eq_iff.mp hblk_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hv₀w₀ (h1.symm.trans h2)
            · exact hv₀w₀ (h2.symm.trans h1)
          · have hre : edgeEnum r = critEdge :=
            Subtype.ext (hreq.trans (hblk_eq.trans hcrit_eq.symm))
            have hrj : r = ⟨jstar, hjstar_lt⟩ := edgeEnum.injective hre
            have : r.1 = jstar := congrArg Fin.val hrj
            omega
        refine ⟨hxy.ne, s(x, y), hed, ?_, rfl⟩
        simp only [hnotJ, ↓reduceDIte, bitsOfGraph_apply, decide_eq_true_eq,
          SimpleGraph.mem_edgeSet]
        exact hxy
    dsimp only [g]
    rw [restrictFun_apply, graphBoolFun_apply, hgraph]
    exact hH_one
  have hg_true : g (fun _ => true) = 0 := by
    have hgraph : graphOfBits (fun e : EdgeIdx (p ^ ℓ) =>
        if _h : e ∈ J then true else bitsOfGraph Hstar e) = Hseq (jstar + 1) := by
      ext x y
      simp only [graphOfBits_adj, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro ⟨hxyne, ed, hed, htrue, heq⟩
        by_cases hJ : ⟨ed, hed⟩ ∈ J
        · rcases (Finset.mem_filter.mp hJ).2 with ⟨a, b, ha, hb, hab⟩
          have hab' : s(x, y) = s(a, b) := heq.symm.trans hab
          have hblk_eq : s(block x, block y) = s(v₀, w₀) := by
            rcases Sym2.eq_iff.mp hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [ha, hb]
            · rw [ha, hb, Sym2.eq_swap]
          right
          refine ⟨?_, ⟨jstar, hjstar_lt⟩, Nat.lt_succ_self jstar, hcrit_eq.trans hblk_eq.symm⟩
          intro hbx
          rw [hbx] at hblk_eq
          rcases Sym2.eq_iff.mp hblk_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hv₀w₀ (h1.symm.trans h2)
          · exact hv₀w₀ (h2.symm.trans h1)
        · simp only [hJ, ↓reduceDIte, bitsOfGraph_apply, decide_eq_true_eq] at htrue
          rw [heq] at htrue
          rcases htrue with hF | ⟨hne, r, hr, hreq⟩
          · exact Or.inl hF
          · exact Or.inr ⟨hne, r, Nat.lt_succ_of_lt hr, hreq⟩
      · intro hxy
        have hne : x ≠ y := hxy.ne
        have hed : ¬s(x, y).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hne
        refine ⟨hne, s(x, y), hed, ?_, rfl⟩
        by_cases hJ : ⟨s(x, y), hed⟩ ∈ J
        · simp [hJ]
        · simp only [hJ, ↓reduceDIte, bitsOfGraph_apply, decide_eq_true_eq,
            SimpleGraph.mem_edgeSet]
          rcases hxy with hF | ⟨hblk, r, hr, hreq⟩
          · exact Or.inl hF
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrlt | hreqj
            · exact Or.inr ⟨hblk, r, hrlt, hreq⟩
            · exfalso
              have hrfin : r = ⟨jstar, hjstar_lt⟩ := Fin.ext hreqj
              rw [hrfin] at hreq
              have hblk_eq : s(block x, block y) = s(v₀, w₀) := hreq.symm.trans hcrit_eq
              apply hJ
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases Sym2.eq_iff.mp hblk_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨x, y, h1, h2, rfl⟩
              · exact ⟨y, x, h2, h1, Sym2.eq_swap⟩
    dsimp only [g]
    rw [restrictFun_apply, graphBoolFun_apply, hgraph]
    exact hH_zero
  -- Step 6: Transitivity of `g` (`claim:aut-h-star` + `claim:f-transitive`).
  have hg_trans : IsTransitiveBoolFun g := by
    rw [isTransitiveBoolFun_iff]
    intro e₁ e₂
    rcases (Finset.mem_filter.mp e₁.2).2 with ⟨s₁, t₁, hs₁, ht₁, he₁⟩
    rcases (Finset.mem_filter.mp e₂.2).2 with ⟨s₂, t₂, hs₂, ht₂, he₂⟩
    -- Build vertex permutation `σ` acting by `(swap q, swap r)` on `v₀` and `w₀`, id elsewhere.
    let permCoord : (Fin p × Fin B) × Fin A ≃ (Fin p × Fin B) × Fin A :=
      { toFun := fun ⟨⟨v, q⟩, r⟩ =>
          if v = v₀ then
            ((v, Equiv.swap (e2 s₁).1.2 (e2 s₂).1.2 q), Equiv.swap (e2 s₁).2 (e2 s₂).2 r)
          else if v = w₀ then
            ((v, Equiv.swap (e2 t₁).1.2 (e2 t₂).1.2 q), Equiv.swap (e2 t₁).2 (e2 t₂).2 r)
          else ((v, q), r)
        invFun := fun ⟨⟨v, q⟩, r⟩ =>
          if v = v₀ then
            ((v, Equiv.swap (e2 s₁).1.2 (e2 s₂).1.2 q), Equiv.swap (e2 s₁).2 (e2 s₂).2 r)
          else if v = w₀ then
            ((v, Equiv.swap (e2 t₁).1.2 (e2 t₂).1.2 q), Equiv.swap (e2 t₁).2 (e2 t₂).2 r)
          else ((v, q), r)
        left_inv := fun ⟨⟨v, q⟩, r⟩ => by
          by_cases hv : v = v₀
          · simp [hv]
          · by_cases hw : v = w₀ <;> simp [hv, hw, hv₀w₀.symm]
        right_inv := fun ⟨⟨v, q⟩, r⟩ => by
          by_cases hv : v = v₀
          · simp [hv]
          · by_cases hw : v = w₀ <;> simp [hv, hw, hv₀w₀.symm] }
    let σ : Equiv.Perm (Fin (p ^ ℓ)) := e2.trans (permCoord.trans e2.symm)
    have hσ_block (u : Fin (p ^ ℓ)) : block (σ u) = block u := by
      dsimp [block, σ, permCoord]
      simp only [Equiv.apply_symm_apply]
      split_ifs <;> rfl
    have hσ_clique (u₁ u₂ : Fin (p ^ ℓ)) :
        (σ u₁).1 / p ^ istar = (σ u₂).1 / p ^ istar ↔ u₁.1 / p ^ istar = u₂.1 / p ^ istar := by
      rw [he2_div_clique, he2_div_clique, he2_div_clique, he2_div_clique]
      have hpair : ∀ x y : Fin (p ^ ℓ),
          (e2 x).1.1.1 * B + (e2 x).1.2.1 = (e2 y).1.1.1 * B + (e2 y).1.2.1 ↔
            (e2 x).1.1 = (e2 y).1.1 ∧ (e2 x).1.2 = (e2 y).1.2 := by
        intro x y
        constructor
        · intro hEq
          have hv : (e2 x).1.1 = (e2 y).1.1 := Fin.ext (by
            have h1 := congrArg (· / B) hEq
            rw [mul_comm (e2 x).1.1.1 B, mul_comm (e2 y).1.1.1 B,
              Nat.mul_add_div hB_pos, Nat.mul_add_div hB_pos,
              Nat.div_eq_of_lt (e2 x).1.2.2, Nat.div_eq_of_lt (e2 y).1.2.2] at h1
            simpa using h1)
          have hq : (e2 x).1.2 = (e2 y).1.2 := Fin.ext (by
            have : (e2 x).1.1.1 = (e2 y).1.1.1 := congrArg Fin.val hv
            rw [this] at hEq; omega)
          exact ⟨hv, hq⟩
        · rintro ⟨hv, hq⟩
          rw [hv, hq]
      rw [hpair, hpair]
      have h1 : (e2 (σ u₁)).1.1 = (e2 u₁).1.1 := hσ_block u₁
      have h2 : (e2 (σ u₂)).1.1 = (e2 u₂).1.1 := hσ_block u₂
      rw [h1, h2]
      refine and_congr_right fun hv => ?_
      dsimp [σ, permCoord]
      simp only [Equiv.apply_symm_apply, hv]
      split_ifs
      · exact (Equiv.swap _ _).injective.eq_iff
      · exact (Equiv.swap _ _).injective.eq_iff
      · exact Iff.rfl
    have hσH : ∀ u v, Hstar.Adj (σ u) (σ v) ↔ Hstar.Adj u v := by
      intro u v
      dsimp [Hstar, Hseq, F]
      rw [σ.injective.eq_iff, hσ_clique, hσ_block, hσ_block]
    have hσJ : ∀ e : EdgeIdx (p ^ ℓ), edgePerm σ e ∈ J ↔ e ∈ J := by
      intro ⟨ed, hed⟩
      induction ed using Sym2.ind with
      | _ u v =>
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, edgePerm_val, Sym2.map_mk]
        constructor
        · rintro ⟨a, b, ha, hb, hab⟩
          rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨u, v, by rw [← hσ_block u, h1, ha], by rw [← hσ_block v, h2, hb], rfl⟩
          · exact ⟨v, u, by rw [← hσ_block v, h2, ha], by rw [← hσ_block u, h1, hb], Sym2.eq_swap⟩
        · rintro ⟨a, b, ha, hb, hab⟩
          rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨σ u, σ v, by rw [hσ_block, ha], by rw [hσ_block, hb], rfl⟩
          · exact ⟨σ v, σ u, by rw [hσ_block, ha], by rw [hσ_block, hb], Sym2.eq_swap⟩
    let πJ : Equiv.Perm {e : EdgeIdx (p ^ ℓ) // e ∈ J} :=
      { toFun := fun ⟨e, he⟩ => ⟨edgePerm σ e, (hσJ e).mpr he⟩
        invFun := fun ⟨e, he⟩ =>
          ⟨(edgePerm σ).symm e, (hσJ _).mp (by simpa using he)⟩
        left_inv := fun ⟨e, _⟩ => Subtype.ext ((edgePerm σ).symm_apply_apply e)
        right_inv := fun ⟨e, _⟩ => Subtype.ext ((edgePerm σ).apply_symm_apply e) }
    refine ⟨πJ, isBoolFunAut_restrict_of_graphAut Φ Hstar J σ hσH hσJ, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    have hσs : σ s₁ = s₂ := by
      apply e2.injective
      dsimp [σ, permCoord]
      simp only [Equiv.apply_symm_apply]
      have hs1' : (e2 s₁).1.1 = v₀ := hs₁
      have hs2' : (e2 s₂).1.1 = v₀ := hs₂
      rw [ite_eq_left hs1', Equiv.swap_apply_left, Equiv.swap_apply_left, hs1', ← hs2']
    have hσt : σ t₁ = t₂ := by
      apply e2.injective
      dsimp [σ, permCoord]
      simp only [Equiv.apply_symm_apply]
      have ht1' : (e2 t₁).1.1 = w₀ := ht₁
      have ht2' : (e2 t₂).1.1 = w₀ := ht₂
      rw [ite_eq_right (by rw [ht1']; exact hv₀w₀.symm), ite_eq_left ht1',
        Equiv.swap_apply_left, Equiv.swap_apply_left, ht1', ← ht2']
    change (edgePerm σ e₁.1).1 = e₂.1.1
    rw [he₂]
    rcases e₁ with ⟨⟨ed₁, hed₁⟩, _⟩
    dsimp only at he₁ ⊢
    subst he₁
    simp [edgePerm_val, hσs, hσt]
  -- Step 7: Apply prime-power full-degree lemma and lift via restriction formula.
  have hcard_sub : Fintype.card {e : EdgeIdx (p ^ ℓ) // e ∈ J} = p ^ (2 * (ℓ - 1)) := by
    rw [Fintype.card_coe, hJ_card]
  have hmob_g : mobiusCoeff g Finset.univ ≠ 0 :=
    mobiusCoeff_univ_ne_zero_of_transitive_prime_pow hp.out hcard_sub hg_trans
      (by rw [hg_false, hg_true]; exact h01ne)
  obtain ⟨T, _, hmob_E⟩ := exists_mobiusCoeff_ne_zero_of_restrictFun hmob_g
  let E : Finset (EdgeIdx (p ^ ℓ)) :=
    (Finset.univ : Finset {e : EdgeIdx (p ^ ℓ) // e ∈ J}).map (Function.Embedding.subtype _) ∪ T
  refine ⟨graphOfEdgeSet E, ?_, ?_⟩
  · rwa [← mobiusCoeff_graphBoolFun_eq_altEnum]
  · -- Embed `K_{p^(ℓ-1), p^(ℓ-1)}` into `graphOfEdgeSet E` via `mkBlockVert`.
    rw [hasSubgraphCopy_iff_exists_emb]
    let f : Fin (p ^ (ℓ - 1)) ⊕ Fin (p ^ (ℓ - 1)) → Fin (p ^ ℓ) :=
      Sum.elim (mkBlockVert v₀) (mkBlockVert w₀)
    have hfinj : Function.Injective f := by
      intro x y hxy
      cases x with
      | inl i =>
        cases y with
        | inl j => exact congrArg Sum.inl (hmk_inj v₀ hxy)
        | inr j =>
          have := congrArg block hxy
          dsimp only [f, Sum.elim_inl, Sum.elim_inr] at this
          rw [hmk_block, hmk_block] at this
          exact (hv₀w₀ this).elim
      | inr i =>
        cases y with
        | inl j =>
          have := congrArg block hxy
          dsimp only [f, Sum.elim_inl, Sum.elim_inr] at this
          rw [hmk_block, hmk_block] at this
          exact (hv₀w₀ this.symm).elim
        | inr j => exact congrArg Sum.inr (hmk_inj w₀ hxy)
    refine ⟨⟨f, hfinj⟩, fun u v huv => ?_⟩
    have hed : ¬s(f u, f v).IsDiag := by
      rw [Sym2.mk_isDiag_iff]
      exact hfinj.ne huv.ne
    have hmemJ : ⟨s(f u, f v), hed⟩ ∈ J := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases u with
      | inl i =>
        cases v with
        | inl _ => simp at huv
        | inr j => exact ⟨f (Sum.inl i), f (Sum.inr j), hmk_block v₀ i, hmk_block w₀ j, rfl⟩
      | inr j =>
        cases v with
        | inl i =>
          exact ⟨f (Sum.inl i), f (Sum.inr j), hmk_block v₀ i, hmk_block w₀ j, Sym2.eq_swap⟩
        | inr _ => simp at huv
    have hmemE : ⟨s(f u, f v), hed⟩ ∈ E :=
      Finset.mem_union_left T (Finset.mem_map.mpr ⟨⟨⟨s(f u, f v), hed⟩, hmemJ⟩, Finset.mem_univ _,
        rfl⟩)
    exact (graphOfEdgeSet_adj E).mpr
      ⟨hfinj.ne huv.ne, Finset.mem_map.mpr ⟨⟨s(f u, f v), hed⟩, hmemE, rfl⟩⟩

end MonotoneProperties

end Papers.arxiv_2407_07051
