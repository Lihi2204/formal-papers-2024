module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bal, Louis DeBiasio, Ella
   Oren-Dahan, "On the multicolor Ramsey numbers of balanced double stars", arXiv:2403.05677 (v1),
   https://arxiv.org/abs/2403.05677v1, DOI: https://doi.org/10.1016/j.disc.2025.114748. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import PaperLib.Combinatorics.Ramsey.DoubleStar

import Papers.arxiv_2403_05677.AffineExamples
import Papers.arxiv_2403_05677.CoordBlocking
import Papers.arxiv_2403_05677.CoordBlockingChar23
import Papers.arxiv_2403_05677.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Small-Order and Coordinate Affine-Plane Ramsey Constructions

Supplementary divisibility-free lower-bound constructions for Section 4 (`main.tex:709–727`) of
Bal, DeBiasio, and Oren-Dahan, *On the multicolor Ramsey numbers of balanced double stars*
(`arXiv:2403.05677v1`), proved strictly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_05677.r12_k3_ramsey_lower`: `34 ≤ R_{12}(S_{n, m})` for `1 ≤ m` and
  `n + m = 3` (covering `(r, n, m) = (12, 2, 1)`) via an `11`-color `2`-subspace partition of
  `𝔽_2^5` (`Fin 32`) plus a color-`11` star `K_{1, 32}`.
- `Papers.arxiv_2403_05677.ag28_k3_ramsey_lower`, `Papers.arxiv_2403_05677.ag28_k4_ramsey_lower`:
  `AG(2, 8)` (`Fin 8 × Fin 8`) lower bounds `29 ≤ R_r(G)` (`9 ≤ r`, `|V(G)| = 5`, via
  Denniston's `(28, 4)`-arc) and `33 ≤ R_r(G)` (`9 ≤ r`, `|V(G)| = 6`, via an explicit
  `(32, 5)`-arc).
- `Papers.arxiv_2403_05677.affinePlane_coord_mod_sub_four_ramsey_lower`: coordinate affine-plane
  `k % (r - 1) = r - 5` bound `(r - 1) * k + 1 ≤ R_r(G)` over any finite field `K` of order
  `r - 1` (in any characteristic), via a `3`-blocking set of size at most `4(r - 1)` for
  `5 ≤ r - 1` and a constant blowup for `r - 1 < 5`.
- `Papers.arxiv_2403_05677.affinePlane_coord_ge_order_ramsey_lower`: coordinate affine-plane
  dual-conic bound `(r - 1) * k + 1 ≤ R_r(G)` for all `r - 1 ≤ k` over any finite field `K` of
  order `r - 1` (eliminating divisibility in all regimes `n + m ≥ r - 1` over prime-power orders).
- `Papers.arxiv_2403_05677.ag29_k3_ramsey_lower`, `Papers.arxiv_2403_05677.ag29_k4_ramsey_lower`,
  `Papers.arxiv_2403_05677.ag29_k5_ramsey_lower`: `AG(2, 9)` (`Fin 9 × Fin 9`) lower bounds
  `28 ≤ R_r(G)` (`10 ≤ r`, `|V(G)| = 5`, via the Hermitian `(27, 4)`-arc), `37 ≤ R_r(G)`
  (`10 ≤ r`, `|V(G)| = 6`, via an explicit `(36, 5)`-arc), and `46 ≤ R_r(G)` (`10 ≤ r`,
  `|V(G)| = 7`, via an explicit `(45, 6)`-arc).
-/

public section

namespace Papers.arxiv_2403_05677

open SimpleGraph

section F2FiveStar

private def r12DirFun (d : Fin 32) : Fin 11 :=
  match d.1 with
  | 1 | 2 | 3 => 0
  | 4 | 5 => 1
  | 6 | 7 => 2
  | 8 | 16 | 24 => 3
  | 9 | 18 | 27 => 4
  | 10 | 20 | 30 => 5
  | 11 | 22 | 29 => 6
  | 12 | 19 | 31 => 7
  | 13 | 17 | 28 => 8
  | 14 | 23 | 25 => 9
  | 15 | 21 | 26 => 10
  | _ => 0

private def r12Subspace (c : Fin 11) : Finset (Fin 32) :=
  match c.1 with
  | 0 => {0, 1, 2, 3}
  | 1 => {0, 1, 4, 5}
  | 2 => {0, 1, 6, 7}
  | 3 => {0, 8, 16, 24}
  | 4 => {0, 9, 18, 27}
  | 5 => {0, 10, 20, 30}
  | 6 => {0, 11, 22, 29}
  | 7 => {0, 12, 19, 31}
  | 8 => {0, 13, 17, 28}
  | 9 => {0, 14, 23, 25}
  | _ => {0, 15, 21, 26}

private lemma r12Subspace_card (c : Fin 11) : (r12Subspace c).card = 4 := by
  revert c; decide

private lemma r12DirFun_mem (x y : Fin 32) (hxy : x ≠ y) :
    (⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow (n := 5) x.isLt y.isLt⟩ : Fin 32) ∈
      r12Subspace (r12DirFun ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow (n := 5) x.isLt y.isLt⟩) := by
  have hall : ∀ a b : Fin 32, a ≠ b →
      (⟨a.1 ^^^ b.1, Nat.xor_lt_two_pow (n := 5) a.isLt b.isLt⟩ : Fin 32) ∈
        r12Subspace (r12DirFun ⟨a.1 ^^^ b.1, Nat.xor_lt_two_pow (n := 5) a.isLt b.isLt⟩) := by
    decide
  exact hall x y hxy

private lemma r12Subspace_xor (c : Fin 11) (a b : Fin 32)
    (ha : a ∈ r12Subspace c) (hb : b ∈ r12Subspace c) :
    (⟨a.1 ^^^ b.1, Nat.xor_lt_two_pow (n := 5) a.isLt b.isLt⟩ : Fin 32) ∈ r12Subspace c := by
  revert c a b; decide

private lemma r12_xor_comm (x y : Fin 32) :
    (⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow (n := 5) x.isLt y.isLt⟩ : Fin 32) =
      ⟨y.1 ^^^ x.1, Nat.xor_lt_two_pow (n := 5) y.isLt x.isLt⟩ := by
  ext; exact Nat.xor_comm x.1 y.1

private lemma r12_xor_trans (x y z : Fin 32) :
    ((⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow (n := 5) x.isLt y.isLt⟩ : Fin 32).1 ^^^
      (⟨y.1 ^^^ z.1, Nat.xor_lt_two_pow (n := 5) y.isLt z.isLt⟩ : Fin 32).1) =
        x.1 ^^^ z.1 := by
  rw [Nat.xor_assoc, ← Nat.xor_assoc y.1 y.1 z.1, Nat.xor_self, Nat.zero_xor]

private lemma r12Subspace_zero (c : Fin 11) : (0 : Fin 32) ∈ r12Subspace c := by
  revert c; decide

private lemma r12_xor_self (x : Fin 32) :
    (⟨x.1 ^^^ x.1, Nat.xor_lt_two_pow (n := 5) x.isLt x.isLt⟩ : Fin 32) = 0 := by
  ext; exact Nat.xor_self x.1

/-- Unconditional `12`-color lower bound `34 ≤ R_{12}(S_{n, m})` for `1 ≤ n`, `1 ≤ m`, and
`n + m = 3` (including `(r, n, m) = (12, 2, 1)`), proved via an `11`-color `2`-subspace partition of
`𝔽_2^5` plus a star `K_{1, 32}` in color `11`. -/
theorem r12_k3_ramsey_lower {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hsum : n + m = 3) :
    34 ≤ edgeRamseyNumber (fun _ : Fin 12 ↦ doubleStar n m) := by
  classical
  by_contra hlt
  push Not at hlt
  have hle : edgeRamseyNumber (fun _ : Fin 12 ↦ doubleStar n m) ≤ 33 := by omega
  have hram : (⊤ : SimpleGraph (Fin 33)).IsEdgeRamsey (fun _ : Fin 12 ↦ doubleStar n m) :=
    edgeRamseyNumber_le_iff.mp hle
  let col : Option (Fin 32) → Option (Fin 32) → Fin 12 := fun u v ↦
    match u, v with
    | some x, some y =>
        ⟨(r12DirFun ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow (n := 5) x.isLt y.isLt⟩).1, by omega⟩
    | _, _ => ⟨11, by omega⟩
  have hcol_symm : ∀ u v : Option (Fin 32), col u v = col v u := by
    intro u v
    rcases u with _ | x <;> rcases v with _ | y
    · rfl
    · rfl
    · rfl
    · refine Fin.ext ?_
      simp only [col]
      rw [r12_xor_comm x y]
  let C : TopEdgeLabeling (Option (Fin 32)) (Fin 12) :=
    EdgeLabeling.mk (fun u v _ ↦ col u v) (fun u v _ ↦ hcol_symm v u)
  let eV : Fin 33 ≃ Option (Fin 32) := (Fintype.equivFinOfCardEq (by simp)).symm
  let C' : TopEdgeLabeling (Fin 33) (Fin 12) := C.pullback eV.toEmbedding
  obtain ⟨c, hc⟩ := isEdgeRamsey_iff.mp hram C'
  have hcV : doubleStar n m ⊑ C.labelGraph c :=
    hc.trans (Copy.isContained_labelGraph_pullback
      ⟨⟨eV, fun {a b} hab ↦ by simpa [top_adj] using eV.injective.ne hab⟩, eV.injective⟩ C c)
  obtain ⟨f⟩ := hcV
  by_cases hc11 : c.1 = 11
  · have hno_some_edge : ∀ {u v : Option (Fin 32)},
        (C.labelGraph c).Adj u v → u = none ∨ v = none := by
      intro u v huv
      obtain ⟨_, hce⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
      have hce' : col u v = c := by simpa [C, EdgeLabeling.get_mk] using hce
      cases hu : u with
      | none => exact Or.inl rfl
      | some x =>
        cases hv : v with
        | none => exact Or.inr rfl
        | some y =>
          simp only [col, hu, hv] at hce'
          have hlt11 := (r12DirFun
            ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow (n := 5) x.isLt y.isLt⟩).isLt
          have heq := congrArg Fin.val hce'
          simp only at heq
          omega
    have hadj0 : (C.labelGraph c).Adj (f (.inl none)) (f (.inr none)) :=
      f.toHom.map_rel (by simp)
    rcases hno_some_edge hadj0 with hleft | hright
    · let j : Fin m := ⟨0, hm⟩
      have hadj1 : (C.labelGraph c).Adj (f (.inr none)) (f (.inr (some j))) :=
        f.toHom.map_rel (by simp)
      rcases hno_some_edge hadj1 with h1 | h2
      · exact absurd (f.injective (h1.trans hleft.symm)) (by simp)
      · exact absurd (f.injective (h2.trans hleft.symm)) (by simp)
    · let i : Fin n := ⟨0, hn⟩
      have hadj1 : (C.labelGraph c).Adj (f (.inl none)) (f (.inl (some i))) :=
        f.toHom.map_rel (by simp)
      rcases hno_some_edge hadj1 with h1 | h2
      · exact absurd (f.injective (h1.trans hright.symm)) (by simp)
      · exact absurd (f.injective (h2.trans hright.symm)) (by simp)
  · let c₀ : Fin 11 := ⟨c.1, by omega⟩
    have hstep : ∀ {u v : Option (Fin 32)}, (C.labelGraph c).Adj u v →
        ∃ x y : Fin 32, u = some x ∧ v = some y ∧
          (⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow (n := 5) x.isLt y.isLt⟩ : Fin 32) ∈
            r12Subspace c₀ := by
      intro u v huv
      obtain ⟨hne, hce⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
      have hce' : col u v = c := by simpa [C, EdgeLabeling.get_mk] using hce
      rcases u with _ | x
      · dsimp only [col] at hce'; exact absurd (congrArg Fin.val hce').symm hc11
      · rcases v with _ | y
        · dsimp only [col] at hce'; exact absurd (congrArg Fin.val hce').symm hc11
        · have hxy : x ≠ y := fun h ↦ hne (congrArg some h)
          simp only [col] at hce'
          have hdir : r12DirFun
              ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow (n := 5) x.isLt y.isLt⟩ = c₀ :=
            Fin.ext (by simpa [c₀] using congrArg Fin.val hce')
          refine ⟨x, y, rfl, rfl, ?_⟩
          rw [← hdir]
          exact r12DirFun_mem x y hxy
    have hadj0 : (C.labelGraph c).Adj (f (.inl none)) (f (.inr none)) :=
      f.toHom.map_rel (by simp)
    obtain ⟨x₀, -, hx₀, -, -⟩ := hstep hadj0
    have hwalk : ∀ {w₁ w₂ : Option (Fin n) ⊕ Option (Fin m)},
        (doubleStar n m).Walk w₁ w₂ →
        ∀ a : Fin 32, f w₁ = some a →
          (⟨x₀.1 ^^^ a.1, Nat.xor_lt_two_pow (n := 5) x₀.isLt a.isLt⟩ : Fin 32) ∈
            r12Subspace c₀ →
        ∃ b : Fin 32, f w₂ = some b ∧
          (⟨x₀.1 ^^^ b.1, Nat.xor_lt_two_pow (n := 5) x₀.isLt b.isLt⟩ : Fin 32) ∈
            r12Subspace c₀ := by
      intro w₁ w₂ p
      induction p with
      | nil => exact fun a ha hmem ↦ ⟨a, ha, hmem⟩
      | cons hadj _ ih =>
        intro a ha hmem
        obtain ⟨x, y, hx, hy, hxy_mem⟩ := hstep (f.toHom.map_rel hadj)
        have hax : a = x := Option.some.inj (ha.symm.trans hx)
        subst hax
        have hcomb := r12Subspace_xor c₀ _ _ hmem hxy_mem
        have hcomb' : (⟨x₀.1 ^^^ y.1, Nat.xor_lt_two_pow (n := 5) x₀.isLt y.isLt⟩ : Fin 32) ∈
            r12Subspace c₀ := by
          convert hcomb using 1
          ext
          exact (r12_xor_trans x₀ a y).symm
        exact ih y hy hcomb'
    have hconn := (isTree_doubleStar n m).1
    have hmem_all : ∀ w : Option (Fin n) ⊕ Option (Fin m),
        ∃ b : Fin 32, f w = some b ∧
          (⟨x₀.1 ^^^ b.1, Nat.xor_lt_two_pow (n := 5) x₀.isLt b.isLt⟩ : Fin 32) ∈
            r12Subspace c₀ := fun w ↦ by
      have h0mem : (⟨x₀.1 ^^^ x₀.1, Nat.xor_lt_two_pow (n := 5) x₀.isLt x₀.isLt⟩ : Fin 32) ∈
          r12Subspace c₀ := by
        rw [r12_xor_self]
        exact r12Subspace_zero c₀
      exact hwalk (hconn (.inl none) w).some x₀ hx₀ h0mem
    let g : Option (Fin n) ⊕ Option (Fin m) → Fin 32 := fun w ↦
      ⟨x₀.1 ^^^ (hmem_all w).choose.1,
        Nat.xor_lt_two_pow (n := 5) x₀.isLt (hmem_all w).choose.isLt⟩
    have hg_inj : Function.Injective g := by
      intro w₁ w₂ heq
      have hx : (hmem_all w₁).choose = (hmem_all w₂).choose := by
        have hv : x₀.1 ^^^ (hmem_all w₁).choose.1 = x₀.1 ^^^ (hmem_all w₂).choose.1 :=
          congrArg Fin.val heq
        have hv2 := congrArg (fun t ↦ x₀.1 ^^^ t) hv
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor,
          ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hv2
        exact Fin.ext hv2
      exact f.injective ((hmem_all w₁).choose_spec.1.trans
        (hx ▸ (hmem_all w₂).choose_spec.1.symm))
    have hcard_img : (Finset.univ.image g).card = 5 := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_sum,
        Fintype.card_option, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
      omega
    have hsub : Finset.univ.image g ⊆ r12Subspace c₀ := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨w, -, rfl⟩
      exact (hmem_all w).choose_spec.2
    have hle4 := (Finset.card_le_card hsub).trans (r12Subspace_card c₀).le
    omega

end F2FiveStar

section AG28Constructions

private def add8 (a b : Fin 8) : Fin 8 :=
  ⟨a.1 ^^^ b.1, Nat.xor_lt_two_pow (n := 3) a.isLt b.isLt⟩

private def xtime8 (a : Fin 8) : Fin 8 :=
  ⟨(a.1 <<< 1) ^^^ (if 4 ≤ a.1 then 11 else 0), by
    have ha := a.isLt
    revert a; decide⟩

private def mul8 (a b : Fin 8) : Fin 8 :=
  let a1 := xtime8 a
  let a2 := xtime8 a1
  let s0 : Fin 8 := if b.1 % 2 = 1 then a else 0
  let s1 : Fin 8 := if (b.1 / 2) % 2 = 1 then a1 else 0
  let s2 : Fin 8 := if b.1 / 4 = 1 then a2 else 0
  add8 (add8 s0 s1) s2

private def inv8 (a : Fin 8) : Fin 8 :=
  match a.1 with
  | 1 => 1
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 2
  | 6 => 3
  | 7 => 4
  | _ => 0

private lemma add8_comm (a b : Fin 8) : add8 a b = add8 b a := by
  ext; exact Nat.xor_comm a.1 b.1

private lemma add8_assoc (a b c : Fin 8) : add8 (add8 a b) c = add8 a (add8 b c) := by
  ext; exact Nat.xor_assoc a.1 b.1 c.1

private lemma add8_self (a : Fin 8) : add8 a a = 0 := by
  ext; exact Nat.xor_self a.1

private lemma add8_eq_zero_iff (a b : Fin 8) : add8 a b = 0 ↔ a = b := by
  revert a b; decide

private lemma mul8_comm (a b : Fin 8) : mul8 a b = mul8 b a := by
  revert a b; decide

private lemma mul8_add8 (a b c : Fin 8) : mul8 a (add8 b c) = add8 (mul8 a b) (mul8 a c) := by
  revert a b c; decide

private lemma mul8_assoc (a b c : Fin 8) : mul8 (mul8 a b) c = mul8 a (mul8 b c) := by
  revert a b c; decide

private lemma mul8_one (a : Fin 8) : mul8 a 1 = a := by
  revert a; decide

private lemma mul8_inv8 (a : Fin 8) (ha : a ≠ 0) : mul8 a (inv8 a) = 1 := by
  revert a; decide

private def lineId8 (d : Fin 9) (p : Fin 8 × Fin 8) : Fin 8 :=
  if h : d.1 = 8 then p.1
  else add8 p.2 (mul8 ⟨d.1, by omega⟩ p.1)

private def dir8 (p q : Fin 8 × Fin 8) : Fin 9 :=
  if p.1 = q.1 then 8
  else ⟨(mul8 (add8 p.2 q.2) (inv8 (add8 p.1 q.1))).1, by omega⟩

private lemma dir8_symm (p q : Fin 8 × Fin 8) : dir8 p q = dir8 q p := by
  by_cases h : p.1 = q.1
  · have hp : dir8 p q = 8 := ite_eq_left_iff.mpr fun hc ↦ absurd h hc
    have hq : dir8 q p = 8 := ite_eq_left_iff.mpr fun hc ↦ absurd h.symm hc
    exact hp.trans hq.symm
  · have h' : q.1 ≠ p.1 := Ne.symm h
    simp only [dir8, h, h', ↓reduceIte, add8_comm p.2 q.2, add8_comm p.1 q.1]

private lemma lineId8_dir8 (p q : Fin 8 × Fin 8) :
    lineId8 (dir8 p q) p = lineId8 (dir8 p q) q := by
  by_cases h : p.1 = q.1
  · simp [dir8, lineId8, h]
  · have hne : add8 p.1 q.1 ≠ 0 := mt (add8_eq_zero_iff p.1 q.1).mp h
    set d : Fin 8 := mul8 (add8 p.2 q.2) (inv8 (add8 p.1 q.1))
    have hd_lt : d.1 < 8 := d.isLt
    have hdir : dir8 p q = ⟨d.1, by omega⟩ := by simp [dir8, h, d]
    rw [hdir]
    simp only [lineId8, Nat.ne_of_lt hd_lt, ↓reduceDIte]
    have hmul : mul8 d (add8 p.1 q.1) = add8 p.2 q.2 := by
      dsimp only [d]
      rw [mul8_assoc, mul8_comm (inv8 _) (add8 p.1 q.1), mul8_inv8 _ hne, mul8_one]
    have hdist : add8 (mul8 d p.1) (mul8 d q.1) = add8 p.2 q.2 := by
      rw [← mul8_add8, hmul]
    refine (add8_eq_zero_iff _ _).mp ?_
    calc add8 (add8 p.2 (mul8 d p.1)) (add8 q.2 (mul8 d q.1))
        = add8 (add8 p.2 q.2) (add8 (mul8 d p.1) (mul8 d q.1)) := by
          simp only [add8_assoc]; rw [add8_comm (mul8 d p.1) (add8 q.2 (mul8 d q.1)),
            add8_assoc, add8_comm (mul8 d q.1) (mul8 d p.1)]
      _ = add8 (add8 p.2 q.2) (add8 p.2 q.2) := by rw [hdist]
      _ = 0 := add8_self _

private lemma ag28_subset_ramsey_lower {r : ℕ} (hr : 9 ≤ r)
    (T : Finset (Fin 8 × Fin 8)) (M : ℕ)
    (hT : ∀ d : Fin 9, ∀ c : Fin 8, (T.filter fun p ↦ lineId8 d p = c).card ≤ M)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = M + 1) (hM1 : 1 ≤ M) :
    T.card + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  by_contra hlt
  push Not at hlt
  have hle : edgeRamseyNumber (fun _ : Fin r ↦ G) ≤ T.card := by omega
  have hram : (⊤ : SimpleGraph (Fin T.card)).IsEdgeRamsey (fun _ : Fin r ↦ G) :=
    edgeRamseyNumber_le_iff.mp hle
  let col : {p : Fin 8 × Fin 8 // p ∈ T} → {p : Fin 8 × Fin 8 // p ∈ T} → Fin r :=
    fun u v ↦ ⟨(dir8 u.1 v.1).1, Nat.lt_of_lt_of_le (dir8 u.1 v.1).isLt hr⟩
  have hcol_symm : ∀ u v : {p : Fin 8 × Fin 8 // p ∈ T}, col u v = col v u := fun u v ↦
    Fin.ext (by simp only [col]; exact congrArg (Fin.val : Fin 9 → ℕ) (dir8_symm u.1 v.1))
  let C : TopEdgeLabeling {p : Fin 8 × Fin 8 // p ∈ T} (Fin r) :=
    EdgeLabeling.mk (fun u v _ ↦ col u v) (fun u v _ ↦ hcol_symm v u)
  have hcardT : Fintype.card {p : Fin 8 × Fin 8 // p ∈ T} = T.card := Fintype.card_coe T
  let eV : Fin T.card ≃ {p : Fin 8 × Fin 8 // p ∈ T} := (Fintype.equivFinOfCardEq hcardT).symm
  let C' : TopEdgeLabeling (Fin T.card) (Fin r) := C.pullback eV.toEmbedding
  obtain ⟨c, hc⟩ := isEdgeRamsey_iff.mp hram C'
  have hcV : G ⊑ C.labelGraph c :=
    hc.trans (Copy.isContained_labelGraph_pullback
      ⟨⟨eV, fun {a b} hab ↦ by simpa [top_adj] using eV.injective.ne hab⟩, eV.injective⟩ C c)
  obtain ⟨f⟩ := hcV
  obtain ⟨w₀⟩ := hG.nonempty
  have hc9 : c.1 < 9 := by
    have hnontriv : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hW]; omega)
    obtain ⟨w₁, hw₁⟩ := exists_ne w₀
    have ⟨p⟩ := hG w₀ w₁
    have hstep1 : ∃ w₂ : W, G.Adj w₀ w₂ := by
      cases p with
      | nil => exact absurd rfl hw₁.symm
      | cons hadj _ => exact ⟨_, hadj⟩
    obtain ⟨w₂, hw₂⟩ := hstep1
    have hadj := f.toHom.map_rel hw₂
    obtain ⟨_, hce⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp hadj
    have hce' : col (f w₀) (f w₂) = c := by simpa [C, EdgeLabeling.get_mk] using hce
    have hlt9 := (dir8 (f w₀).1 (f w₂).1).isLt
    have heq := congrArg Fin.val hce'
    simp only [col] at heq
    omega
  let d₀ : Fin 9 := ⟨c.1, hc9⟩
  let c₀ : Fin 8 := lineId8 d₀ (f w₀).1
  have hstep : ∀ {u v : {p : Fin 8 × Fin 8 // p ∈ T}},
      (C.labelGraph c).Adj u v → lineId8 d₀ u.1 = c₀ → lineId8 d₀ v.1 = c₀ := by
    intro u v huv hu
    obtain ⟨_, hce⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
    have hce' : col u v = c := by simpa [C, EdgeLabeling.get_mk] using hce
    have hd : dir8 u.1 v.1 = d₀ := Fin.ext (by simpa [col, d₀] using congrArg Fin.val hce')
    rw [← hu, ← hd]
    exact (lineId8_dir8 u.1 v.1).symm
  have hwalk : ∀ {w₁ w₂ : W}, G.Walk w₁ w₂ →
      lineId8 d₀ (f w₁).1 = c₀ → lineId8 d₀ (f w₂).1 = c₀ := by
    intro w₁ w₂ p
    induction p with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hstep (f.toHom.map_rel hadj) ha)
  have hmem : ∀ w : W, (f w).1 ∈ T.filter fun p ↦ lineId8 d₀ p = c₀ := fun w ↦
    Finset.mem_filter.mpr ⟨(f w).2, hwalk (hG w₀ w).some rfl⟩
  let g : W → Fin 8 × Fin 8 := fun w ↦ (f w).1
  have hg_inj : Function.Injective g := fun w₁ w₂ h ↦ f.injective (Subtype.ext h)
  have hcard_le : Fintype.card W ≤ (T.filter fun p ↦ lineId8 d₀ p = c₀).card := by
    calc Fintype.card W
        = (Finset.univ.image g).card := by
          rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ]
      _ ≤ (T.filter fun p ↦ lineId8 d₀ p = c₀).card := Finset.card_le_card fun p hp ↦ by
          rcases Finset.mem_image.mp hp with ⟨w, -, rfl⟩
          exact hmem w
  have hM := hT d₀ c₀
  omega

private def denniston28 : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter fun p : Fin 8 × Fin 8 ↦
    (add8 (add8 (mul8 p.1 p.1) (mul8 p.1 p.2)) (mul8 p.2 p.2)).1 < 4

private lemma denniston28_card : denniston28.card = 28 := by decide

private lemma denniston28_line_bound (d : Fin 9) (c : Fin 8) :
    (denniston28.filter fun p ↦ lineId8 d p = c).card ≤ 4 := by
  revert d c; decide

private def arc32Order8 : Finset (Fin 8 × Fin 8) :=
  {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 3), (1, 5), (1, 7),
   (2, 2), (2, 3), (2, 4), (2, 7), (3, 0), (3, 1), (3, 3), (3, 5),
   (3, 6), (4, 1), (4, 2), (4, 5), (4, 6), (4, 7), (5, 0), (5, 1),
   (5, 6), (5, 7), (6, 0), (6, 2), (6, 5), (6, 6), (6, 7), (7, 3)}

private lemma arc32Order8_card : arc32Order8.card = 32 := by decide

private lemma arc32Order8_line_bound (d : Fin 9) (c : Fin 8) :
    (arc32Order8.filter fun p ↦ lineId8 d p = c).card ≤ 5 := by
  revert d c; decide

/-- `AG(2, 8)` Denniston `(28, 4)`-arc lower bound: `29 ≤ R_r(G)` for every `r ≥ 9` and every
connected `5`-vertex graph `G`. -/
theorem ag28_k3_ramsey_lower {r : ℕ} (hr : 9 ≤ r) {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hG : G.Connected) (hW : Fintype.card W = 5) :
    29 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  have h := ag28_subset_ramsey_lower hr denniston28 4 denniston28_line_bound hG hW (by omega)
  rwa [denniston28_card] at h

/-- `AG(2, 8)` explicit `(32, 5)`-arc lower bound: `33 ≤ R_r(G)` for every `r ≥ 9` and every
connected `6`-vertex graph `G`. -/
theorem ag28_k4_ramsey_lower {r : ℕ} (hr : 9 ≤ r) {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hG : G.Connected) (hW : Fintype.card W = 6) :
    33 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  have h := ag28_subset_ramsey_lower hr arc32Order8 5 arc32Order8_line_bound hG hW (by omega)
  rwa [arc32Order8_card] at h

end AG28Constructions

section CoordFourBlocking

/-- Coordinate affine-plane `k % (r - 1) = r - 5` construction: over any finite field `K` of
cardinality `r - 1` (in any characteristic), every connected graph `G` on `k + 2` vertices
satisfies `(r - 1) * k + 1 ≤ R_r(G)`. -/
theorem affinePlane_coord_mod_sub_four_ramsey_lower {K : Type*} [Field K] [Fintype K]
    {r k : ℕ} (hcard : Fintype.card K = r - 1)
    (hmod : k % (r - 1) = r - 5) {W : Type*} [Fintype W] {G : SimpleGraph W}
    (hG : G.Connected) (hW : Fintype.card W = k + 2) :
    (r - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  set q := r - 1
  have hord : Configuration.AffinePlane.order (K × K) (Configuration.AffinePlaneLine K) = q := by
    rw [Configuration.affineOrder_coord_eq_card, Nat.card_eq_fintype_card, hcard]
  have hq2 : 2 ≤ q := by
    rw [← hord]
    exact Configuration.AffinePlane.two_le_order
  by_cases hq5 : 5 ≤ q
  · have hk_eq : k = q * (k / q) + (q - 4) := by
      have := Nat.div_add_mod k q
      omega
    obtain ⟨B, hBcard, hBline⟩ := coord_four_blocking_bound (K := K) (hcard ▸ hq5)
    have hcomp_card : q * (q - 4) ≤ (Finset.univ \ B).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_prod, hcard]
      have hB' : B.card ≤ 4 * q := by rw [← hcard]; exact hBcard
      have hBq2 : B.card ≤ q * q := hB'.trans (by nlinarith)
      zify [show 4 ≤ q by omega, hBq2] at hB' ⊢
      nlinarith
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcomp_card
    refine affinePlane_weighted_subset_bound hord rfl hG hW T (q - 4) hk_eq hTcard ?_
    rintro S ⟨l, hl⟩
    have hScard : S.card = q := by
      have hpc := Configuration.AffinePlane.pointCount_eq (P := K × K) l
      rw [hord] at hpc
      have hnat : Nat.card {p : K × K // p ∈ l} = q := hpc
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnat
      have hSeq : S = Finset.univ.filter fun p : K × K ↦ p ∈ l := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl]
      rw [hSeq]
      convert hnat
    have hB3 := hBline S ⟨l, hl⟩
    have hdisj : Disjoint (S ∩ T) (S ∩ B) := by
      rw [Finset.disjoint_left]
      intro p hpT hpB
      exact (Finset.mem_sdiff.mp (hTsub (Finset.mem_inter.mp hpT).2)).2
        (Finset.mem_inter.mp hpB).2
    have hunion : (S ∩ T) ∪ (S ∩ B) ⊆ S :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hsum : (S ∩ T).card + (S ∩ B).card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hunion
    omega
  · have hdiv : k = q * (k / q) := by
      have := Nat.div_add_mod k q
      omega
    let w : K × K → ℕ := fun _ ↦ k / q
    have hsum_w : (∑ p : K × K, w p) = q * k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcard, smul_eq_mul]
      calc q * q * (k / q) = q * (q * (k / q)) := by ring
        _ = q * k := by rw [← hdiv]
    have hline : ∀ S : Finset (K × K),
        (∃ l : Configuration.AffinePlaneLine K, ∀ p : K × K, p ∈ S ↔ p ∈ l) →
        (∑ p ∈ S, w p) ≤ k + 1 := by
      rintro S ⟨l, hl⟩
      have hpc := Configuration.AffinePlane.pointCount_eq (P := K × K) l
      rw [hord] at hpc
      have hnat : Nat.card {p : K × K // p ∈ l} = q := hpc
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnat
      have hSeq : S = Finset.univ.filter fun p : K × K ↦ p ∈ l := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl]
      have hScard : S.card = q := by rw [hSeq]; convert hnat
      rw [Finset.sum_const, smul_eq_mul, hScard, ← hdiv]
      omega
    have hmain := affinePlane_weighted_blowup_ramsey_lower hord w hline hG hW
    rwa [hsum_w] at hmain

end CoordFourBlocking

section CoordDualConic

private noncomputable def dualConicLine (K : Type*) [Field K] (t : K) :
    Configuration.AffinePlaneLine K :=
  ⟨AffineSubspace.mk' ((0 : K), -(t ^ 2)) (Submodule.span K {((1 : K), -t)}), by
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton (by intro h; exact one_ne_zero (congrArg Prod.fst h))⟩

private lemma mem_dualConicLine_iff {K : Type*} [Field K] {t : K} {p : K × K} :
    p ∈ dualConicLine K t ↔ t ^ 2 + p.1 * t + p.2 = 0 := by
  change p ∈ AffineSubspace.mk' ((0 : K), -(t ^ 2)) (Submodule.span K {((1 : K), -t)}) ↔ _
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have h1 : c = p.1 := by simpa using congrArg Prod.fst hc
    have h2 : c * (-t) = p.2 - -(t ^ 2) := by simpa using congrArg Prod.snd hc
    rw [h1] at h2
    linear_combination -h2
  · intro h
    refine ⟨p.1, Prod.ext (by simp) ?_⟩
    change p.1 * (-t) = p.2 - -(t ^ 2)
    linear_combination -h

private lemma dualConicLine_direction_injective (K : Type*) [Field K] :
    Function.Injective fun t : K ↦ Configuration.directionOf (K × K) (dualConicLine K t) := by
  intro t₁ t₂ hdir
  have hpar : Configuration.Parallel (K × K) (dualConicLine K t₁) (dualConicLine K t₂) :=
    Configuration.directionOf_eq_iff.mp hdir
  by_contra hne
  have hp1 : (-(t₁ + t₂), t₁ * t₂) ∈ dualConicLine K t₁ := by
    rw [mem_dualConicLine_iff]; ring
  have hp2 : (-(t₁ + t₂), t₁ * t₂) ∈ dualConicLine K t₂ := by
    rw [mem_dualConicLine_iff]; ring
  have heq : dualConicLine K t₁ = dualConicLine K t₂ := hpar.eq_of_mem hp1 hp2
  have hmem0 : ((0 : K), -(t₁ ^ 2)) ∈ dualConicLine K t₂ := by
    rw [← heq, mem_dualConicLine_iff]; ring
  have hmem1 : ((1 : K), -t₁ - t₁ ^ 2) ∈ dualConicLine K t₂ := by
    rw [← heq, mem_dualConicLine_iff]; ring
  rw [mem_dualConicLine_iff] at hmem0 hmem1
  exact hne (by linear_combination hmem0 - hmem1)

private lemma dualConicLine_card_le_two {K : Type*} [Field K] [Finite K] (p : K × K) :
    Nat.card {t : K // p ∈ dualConicLine K t} ≤ 2 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_contra hgt
  push Not at hgt
  let S : Finset K := Finset.univ.filter fun t : K ↦ p ∈ dualConicLine K t
  change 2 < S.card at hgt
  obtain ⟨t₁, ht1, t₂, ht2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hne3 : ((S.erase t₁).erase t₂).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, ht2⟩),
      Finset.card_erase_of_mem ht1]
    omega
  obtain ⟨t₃, ht3'⟩ := hne3
  have h23 : t₂ ≠ t₃ := (Finset.ne_of_mem_erase ht3').symm
  have ht3'' := Finset.mem_of_mem_erase ht3'
  have h13 : t₁ ≠ t₃ := (Finset.ne_of_mem_erase ht3'').symm
  have ht3 := Finset.mem_of_mem_erase ht3''
  have e1 : t₁ ^ 2 + p.1 * t₁ + p.2 = 0 :=
    mem_dualConicLine_iff.mp (Finset.mem_filter.mp ht1).2
  have e2 : t₂ ^ 2 + p.1 * t₂ + p.2 = 0 :=
    mem_dualConicLine_iff.mp (Finset.mem_filter.mp ht2).2
  have e3 : t₃ ^ 2 + p.1 * t₃ + p.2 = 0 :=
    mem_dualConicLine_iff.mp (Finset.mem_filter.mp ht3).2
  have hfac12 : (t₁ - t₂) * (t₁ + t₂ + p.1) = 0 := by linear_combination e1 - e2
  have hsum12 : t₁ + t₂ + p.1 = 0 := (mul_eq_zero.mp hfac12).resolve_left (sub_ne_zero.mpr h12)
  have hfac13 : (t₁ - t₃) * (t₁ + t₃ + p.1) = 0 := by linear_combination e1 - e3
  have hsum13 : t₁ + t₃ + p.1 = 0 := (mul_eq_zero.mp hfac13).resolve_left (sub_ne_zero.mpr h13)
  exact h23 (by linear_combination hsum12 - hsum13)

/-- Coordinate affine-plane dual-conic theorem: over any finite field `K` of cardinality `r - 1`
and for ALL `k ≥ r - 1` (regardless of characteristic or divisibility), every connected graph `G`
on `k + 2` vertices satisfies `(r - 1) * k + 1 ≤ R_r(G)`. -/
theorem affinePlane_coord_ge_order_ramsey_lower {K : Type*} [Field K] [Fintype K]
    {r k : ℕ} (hcard : Fintype.card K = r - 1) (hk : r - 1 ≤ k)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (r - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  have hord : Configuration.AffinePlane.order (K × K) (Configuration.AffinePlaneLine K) =
      r - 1 := by
    rw [Configuration.affineOrder_coord_eq_card, Nat.card_eq_fintype_card, hcard]
  have hq2 : 2 ≤ Configuration.AffinePlane.order (K × K) (Configuration.AffinePlaneLine K) :=
    Configuration.AffinePlane.two_le_order
  set q := r - 1
  have hq_ge2 : 2 ≤ q := by omega
  by_cases hmod : k % q = 0
  · have hdiv : k = q * (k / q) := by
      have := Nat.div_add_mod k q
      omega
    let w : K × K → ℕ := fun _ ↦ k / q
    have hsum_w : (∑ p : K × K, w p) = q * k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcard, smul_eq_mul]
      calc q * q * (k / q) = q * (q * (k / q)) := by ring
        _ = q * k := by rw [← hdiv]
    have hline : ∀ S : Finset (K × K),
        (∃ l : Configuration.AffinePlaneLine K, ∀ p : K × K, p ∈ S ↔ p ∈ l) →
        (∑ p ∈ S, w p) ≤ k + 1 := by
      rintro S ⟨l, hl⟩
      have hpc := Configuration.AffinePlane.pointCount_eq (P := K × K) l
      rw [hord] at hpc
      have hnat : Nat.card {p : K × K // p ∈ l} = q := hpc
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnat
      have hSeq : S = Finset.univ.filter fun p : K × K ↦ p ∈ l := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl]
      have hScard : S.card = q := by rw [hSeq]; convert hnat
      rw [Finset.sum_const, smul_eq_mul, hScard, ← hdiv]
      omega
    have hmain := affinePlane_weighted_blowup_ramsey_lower hord w hline hG hW
    rwa [hsum_w] at hmain
  · have hlt_q : k % q < q := Nat.mod_lt k (by omega)
    set c := q - k % q
    have hc_pos : 1 ≤ c := by omega
    have hc_lt : c < q := by omega
    have hk_eq : k = q * (k / q) + (q - c) := by
      have := Nat.div_add_mod k q
      omega
    have hc_le : c ≤ Fintype.card K := by omega
    let eK : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
    let φ : Fin c → K := fun i ↦ eK (Fin.castLE hc_le i)
    have hφ_inj : Function.Injective φ := eK.injective.comp (Fin.castLE_injective hc_le)
    let l : Fin c → Configuration.AffinePlaneLine K := fun i ↦ dualConicLine K (φ i)
    have hdir_inj : Function.Injective fun i ↦ Configuration.directionOf (K × K) (l i) :=
      (dualConicLine_direction_injective K).comp hφ_inj
    have hcap : ∀ p : K × K, Nat.card {i : Fin c // p ∈ l i} ≤ k / q + 1 := by
      intro p
      let f : {i : Fin c // p ∈ l i} → {t : K // p ∈ dualConicLine K t} :=
        fun ⟨i, hi⟩ ↦ ⟨φ i, hi⟩
      have hf_inj : Function.Injective f := fun ⟨i, _⟩ ⟨j, _⟩ h ↦
        Subtype.ext (hφ_inj (congrArg Subtype.val h))
      have hcard_le : Nat.card {i : Fin c // p ∈ l i} ≤
          Nat.card {t : K // p ∈ dualConicLine K t} := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective f hf_inj
      have h2 := dualConicLine_card_le_two p
      have hq_div : 1 ≤ k / q := Nat.div_pos hk (by omega)
      omega
    exact affinePlane_lines_sub_ramsey_lower hord hc_pos hc_lt hk_eq l hdir_inj hcap hG hW

end CoordDualConic

section AG29Constructions

private def add9 (a b : Fin 9) : Fin 9 :=
  ⟨((a.1 / 3 + b.1 / 3) % 3) * 3 + (a.1 % 3 + b.1 % 3) % 3, by omega⟩

private def neg9 (a : Fin 9) : Fin 9 :=
  ⟨((3 - a.1 / 3) % 3) * 3 + (3 - a.1 % 3) % 3, by omega⟩

private def sub9 (a b : Fin 9) : Fin 9 := add9 a (neg9 b)

private def mul9 (a b : Fin 9) : Fin 9 :=
  let a1 := a.1 / 3
  let a0 := a.1 % 3
  let b1 := b.1 / 3
  let b0 := b.1 % 3
  ⟨((a0 * b1 + a1 * b0) % 3) * 3 + ((a0 * b0 + 2 * (a1 * b1)) % 3), by omega⟩

private def inv9 (a : Fin 9) : Fin 9 :=
  match a.1 with
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 5
  | 5 => 4
  | 6 => 3
  | 7 => 8
  | 8 => 7
  | _ => 0

private lemma add9_comm (a b : Fin 9) : add9 a b = add9 b a := by
  revert a b; decide

private lemma add9_assoc (a b c : Fin 9) : add9 (add9 a b) c = add9 a (add9 b c) := by
  revert a b c; decide

private lemma add9_zero (a : Fin 9) : add9 a 0 = a := by
  revert a; decide

private lemma add9_neg9 (a : Fin 9) : add9 a (neg9 a) = 0 := by
  revert a; decide

private lemma sub9_eq_zero_iff (a b : Fin 9) : sub9 a b = 0 ↔ a = b := by
  revert a b; decide

private lemma mul9_comm (a b : Fin 9) : mul9 a b = mul9 b a := by
  revert a b; decide

private lemma mul9_sub9 (a b c : Fin 9) : mul9 a (sub9 b c) = sub9 (mul9 a b) (mul9 a c) := by
  revert a b c; decide

private lemma mul9_assoc (a b c : Fin 9) : mul9 (mul9 a b) c = mul9 a (mul9 b c) := by
  revert a b c; decide

private lemma mul9_one (a : Fin 9) : mul9 a 1 = a := by
  revert a; decide

private lemma mul9_inv9 (a : Fin 9) (ha : a ≠ 0) : mul9 a (inv9 a) = 1 := by
  revert a; decide

private lemma mul9_neg_inv_neg (a b : Fin 9) :
    mul9 (neg9 a) (inv9 (neg9 b)) = mul9 a (inv9 b) := by
  revert a b; decide

private lemma sub9_swap (a b : Fin 9) : sub9 a b = neg9 (sub9 b a) := by
  revert a b; decide

private lemma add9_eq_of_sub9_eq {a b c d : Fin 9} (h : sub9 c d = sub9 b a) :
    add9 a c = add9 b d := by
  have h1 : add9 (add9 a c) (neg9 d) = add9 (add9 b d) (neg9 d) := by
    calc add9 (add9 a c) (neg9 d)
        = add9 a (sub9 c d) := add9_assoc a c (neg9 d)
      _ = add9 a (sub9 b a) := by rw [h]
      _ = add9 a (add9 (neg9 a) b) := by rw [sub9, add9_comm b (neg9 a)]
      _ = add9 (add9 a (neg9 a)) b := (add9_assoc a (neg9 a) b).symm
      _ = add9 0 b := by rw [add9_neg9]
      _ = add9 b 0 := add9_comm 0 b
      _ = b := add9_zero b
      _ = add9 b (add9 d (neg9 d)) := by rw [add9_neg9, add9_zero]
      _ = add9 (add9 b d) (neg9 d) := (add9_assoc b d (neg9 d)).symm
  have h2 := congrArg (fun t ↦ add9 t d) h1
  simpa only [add9_assoc, add9_comm (neg9 d) d, add9_neg9, add9_zero] using h2

private def lineId9 (d : Fin 10) (p : Fin 9 × Fin 9) : Fin 9 :=
  if h : d.1 = 9 then p.1
  else add9 p.2 (mul9 ⟨d.1, by omega⟩ p.1)

private def dir9 (p q : Fin 9 × Fin 9) : Fin 10 :=
  if p.1 = q.1 then 9
  else ⟨(mul9 (sub9 q.2 p.2) (inv9 (sub9 p.1 q.1))).1, by omega⟩

private lemma dir9_symm (p q : Fin 9 × Fin 9) : dir9 p q = dir9 q p := by
  by_cases h : p.1 = q.1
  · have hp : dir9 p q = 9 := ite_eq_left_iff.mpr fun hc ↦ absurd h hc
    have hq : dir9 q p = 9 := ite_eq_left_iff.mpr fun hc ↦ absurd h.symm hc
    exact hp.trans hq.symm
  · have h' : q.1 ≠ p.1 := Ne.symm h
    simp only [dir9, h, h', ↓reduceIte]
    refine Fin.ext ?_
    dsimp only
    rw [sub9_swap q.2 p.2, sub9_swap p.1 q.1, mul9_neg_inv_neg]

private lemma lineId9_dir9 (p q : Fin 9 × Fin 9) :
    lineId9 (dir9 p q) p = lineId9 (dir9 p q) q := by
  by_cases h : p.1 = q.1
  · simp [dir9, lineId9, h]
  · have hne : sub9 p.1 q.1 ≠ 0 := mt (sub9_eq_zero_iff p.1 q.1).mp h
    set d : Fin 9 := mul9 (sub9 q.2 p.2) (inv9 (sub9 p.1 q.1))
    have hd_lt : d.1 < 9 := d.isLt
    have hdir : dir9 p q = ⟨d.1, by omega⟩ := by simp [dir9, h, d]
    rw [hdir]
    simp only [lineId9, Nat.ne_of_lt hd_lt, ↓reduceDIte]
    have hmul : mul9 d (sub9 p.1 q.1) = sub9 q.2 p.2 := by
      dsimp only [d]
      rw [mul9_assoc, mul9_comm (inv9 _) (sub9 p.1 q.1), mul9_inv9 _ hne, mul9_one]
    have hdist : sub9 (mul9 d p.1) (mul9 d q.1) = sub9 q.2 p.2 := by
      rw [← mul9_sub9, hmul]
    exact add9_eq_of_sub9_eq hdist

private lemma ag29_subset_ramsey_lower {r : ℕ} (hr : 10 ≤ r)
    (T : Finset (Fin 9 × Fin 9)) (M : ℕ)
    (hT : ∀ d : Fin 10, ∀ c : Fin 9, (T.filter fun p ↦ lineId9 d p = c).card ≤ M)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = M + 1) (hM1 : 1 ≤ M) :
    T.card + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  by_contra hlt
  push Not at hlt
  have hle : edgeRamseyNumber (fun _ : Fin r ↦ G) ≤ T.card := by omega
  have hram : (⊤ : SimpleGraph (Fin T.card)).IsEdgeRamsey (fun _ : Fin r ↦ G) :=
    edgeRamseyNumber_le_iff.mp hle
  let col : {p : Fin 9 × Fin 9 // p ∈ T} → {p : Fin 9 × Fin 9 // p ∈ T} → Fin r :=
    fun u v ↦ ⟨(dir9 u.1 v.1).1, Nat.lt_of_lt_of_le (dir9 u.1 v.1).isLt hr⟩
  have hcol_symm : ∀ u v : {p : Fin 9 × Fin 9 // p ∈ T}, col u v = col v u := fun u v ↦
    Fin.ext (by simp only [col]; exact congrArg (Fin.val : Fin 10 → ℕ) (dir9_symm u.1 v.1))
  let C : TopEdgeLabeling {p : Fin 9 × Fin 9 // p ∈ T} (Fin r) :=
    EdgeLabeling.mk (fun u v _ ↦ col u v) (fun u v _ ↦ hcol_symm v u)
  have hcardT : Fintype.card {p : Fin 9 × Fin 9 // p ∈ T} = T.card := Fintype.card_coe T
  let eV : Fin T.card ≃ {p : Fin 9 × Fin 9 // p ∈ T} := (Fintype.equivFinOfCardEq hcardT).symm
  let C' : TopEdgeLabeling (Fin T.card) (Fin r) := C.pullback eV.toEmbedding
  obtain ⟨c, hc⟩ := isEdgeRamsey_iff.mp hram C'
  have hcV : G ⊑ C.labelGraph c :=
    hc.trans (Copy.isContained_labelGraph_pullback
      ⟨⟨eV, fun {a b} hab ↦ by simpa [top_adj] using eV.injective.ne hab⟩, eV.injective⟩ C c)
  obtain ⟨f⟩ := hcV
  obtain ⟨w₀⟩ := hG.nonempty
  have hc10 : c.1 < 10 := by
    have hnontriv : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hW]; omega)
    obtain ⟨w₁, hw₁⟩ := exists_ne w₀
    have ⟨p⟩ := hG w₀ w₁
    have hstep1 : ∃ w₂ : W, G.Adj w₀ w₂ := by
      cases p with
      | nil => exact absurd rfl hw₁.symm
      | cons hadj _ => exact ⟨_, hadj⟩
    obtain ⟨w₂, hw₂⟩ := hstep1
    have hadj := f.toHom.map_rel hw₂
    obtain ⟨_, hce⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp hadj
    have hce' : col (f w₀) (f w₂) = c := by simpa [C, EdgeLabeling.get_mk] using hce
    have hlt10 := (dir9 (f w₀).1 (f w₂).1).isLt
    have heq := congrArg Fin.val hce'
    simp only [col] at heq
    omega
  let d₀ : Fin 10 := ⟨c.1, hc10⟩
  let c₀ : Fin 9 := lineId9 d₀ (f w₀).1
  have hstep : ∀ {u v : {p : Fin 9 × Fin 9 // p ∈ T}},
      (C.labelGraph c).Adj u v → lineId9 d₀ u.1 = c₀ → lineId9 d₀ v.1 = c₀ := by
    intro u v huv hu
    obtain ⟨_, hce⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
    have hce' : col u v = c := by simpa [C, EdgeLabeling.get_mk] using hce
    have hd : dir9 u.1 v.1 = d₀ := Fin.ext (by simpa [col, d₀] using congrArg Fin.val hce')
    rw [← hu, ← hd]
    exact (lineId9_dir9 u.1 v.1).symm
  have hwalk : ∀ {w₁ w₂ : W}, G.Walk w₁ w₂ →
      lineId9 d₀ (f w₁).1 = c₀ → lineId9 d₀ (f w₂).1 = c₀ := by
    intro w₁ w₂ p
    induction p with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hstep (f.toHom.map_rel hadj) ha)
  have hmem : ∀ w : W, (f w).1 ∈ T.filter fun p ↦ lineId9 d₀ p = c₀ := fun w ↦
    Finset.mem_filter.mpr ⟨(f w).2, hwalk (hG w₀ w).some rfl⟩
  let g : W → Fin 9 × Fin 9 := fun w ↦ (f w).1
  have hg_inj : Function.Injective g := fun w₁ w₂ h ↦ f.injective (Subtype.ext h)
  have hcard_le : Fintype.card W ≤ (T.filter fun p ↦ lineId9 d₀ p = c₀).card := by
    calc Fintype.card W
        = (Finset.univ.image g).card := by
          rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ]
      _ ≤ (T.filter fun p ↦ lineId9 d₀ p = c₀).card := Finset.card_le_card fun p hp ↦ by
          rcases Finset.mem_image.mp hp with ⟨w, -, rfl⟩
          exact hmem w
  have hM := hT d₀ c₀
  omega

private def hermitian27Order9 : Finset (Fin 9 × Fin 9) :=
  Finset.univ.filter fun p : Fin 9 × Fin 9 ↦
    add9 (mul9 p.2 (mul9 p.2 p.2)) p.2 = mul9 (mul9 p.1 p.1) (mul9 p.1 p.1)

private lemma hermitian27Order9_card : hermitian27Order9.card = 27 := by decide

private lemma hermitian27Order9_line_bound (d : Fin 10) (c : Fin 9) :
    (hermitian27Order9.filter fun p ↦ lineId9 d p = c).card ≤ 4 := by
  revert d c; decide

private def arc36Order9 : Finset (Fin 9 × Fin 9) :=
  {(0, 0), (0, 2), (0, 4), (0, 7), (0, 8), (1, 0), (1, 3), (1, 7), (2, 3),
   (2, 4), (2, 6), (2, 7), (2, 8), (4, 0), (4, 1), (4, 3), (4, 6), (4, 7),
   (5, 0), (5, 2), (5, 4), (5, 5), (5, 8), (6, 0), (6, 2), (6, 8), (7, 1),
   (7, 2), (7, 3), (7, 4), (7, 7), (8, 1), (8, 2), (8, 3), (8, 4), (8, 8)}

private lemma arc36Order9_card : arc36Order9.card = 36 := by decide

private lemma arc36Order9_line_bound (d : Fin 10) (c : Fin 9) :
    (arc36Order9.filter fun p ↦ lineId9 d p = c).card ≤ 5 := by
  revert d c; decide

private def arc45Order9 : Finset (Fin 9 × Fin 9) :=
  {(0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 6), (1, 7), (1, 8), (2, 2),
   (2, 3), (2, 5), (3, 1), (3, 2), (3, 4), (3, 5), (3, 6), (3, 7), (4, 2),
   (4, 3), (4, 4), (4, 5), (4, 7), (4, 8), (5, 0), (5, 2), (5, 4), (5, 5),
   (5, 6), (5, 8), (6, 0), (6, 3), (6, 5), (6, 6), (6, 7), (7, 3), (7, 4),
   (7, 5), (7, 7), (7, 8), (8, 0), (8, 3), (8, 4), (8, 6), (8, 7), (8, 8)}

private lemma arc45Order9_card : arc45Order9.card = 45 := by decide

private lemma arc45Order9_line_bound (d : Fin 10) (c : Fin 9) :
    (arc45Order9.filter fun p ↦ lineId9 d p = c).card ≤ 6 := by
  revert d c; decide

/-- `AG(2, 9)` Hermitian `(27, 4)`-arc lower bound: `28 ≤ R_r(G)` for every `r ≥ 10` and every
connected `5`-vertex graph `G`. -/
theorem ag29_k3_ramsey_lower {r : ℕ} (hr : 10 ≤ r) {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hG : G.Connected) (hW : Fintype.card W = 5) :
    28 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  have h := ag29_subset_ramsey_lower hr hermitian27Order9 4 hermitian27Order9_line_bound
    hG hW (by omega)
  rwa [hermitian27Order9_card] at h

/-- `AG(2, 9)` explicit `(36, 5)`-arc lower bound: `37 ≤ R_r(G)` for every `r ≥ 10` and every
connected `6`-vertex graph `G`. -/
theorem ag29_k4_ramsey_lower {r : ℕ} (hr : 10 ≤ r) {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hG : G.Connected) (hW : Fintype.card W = 6) :
    37 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  have h := ag29_subset_ramsey_lower hr arc36Order9 5 arc36Order9_line_bound hG hW (by omega)
  rwa [arc36Order9_card] at h

/-- `AG(2, 9)` explicit `(45, 6)`-arc lower bound: `46 ≤ R_r(G)` for every `r ≥ 10` and every
connected `7`-vertex graph `G`. -/
theorem ag29_k5_ramsey_lower {r : ℕ} (hr : 10 ≤ r) {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hG : G.Connected) (hW : Fintype.card W = 7) :
    46 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  have h := ag29_subset_ramsey_lower hr arc45Order9 6 arc45Order9_line_bound hG hW (by omega)
  rwa [arc45Order9_card] at h

end AG29Constructions

end Papers.arxiv_2403_05677
