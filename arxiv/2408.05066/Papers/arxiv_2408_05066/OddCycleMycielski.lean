module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "A note on
   semi-transitivity of Mycielski graphs", arXiv:2408.05066, https://arxiv.org/abs/2408.05066.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05066.CutReversal
public import Papers.arxiv_2408_05066.Mycielski

/-!
# Non-Semi-Transitivity of Mycielskians and Extended Mycielskians of Odd Cycles

Formalizes the core non-semi-transitivity theorem for Mycielskians and extended Mycielskians of
odd cycles `C_{2k+1}` (`k ≥ 1`) under standard Lean axioms via a single parametric supergraph
theorem:

1. **Red/blue shadow coloring (`IsRed`, `IsBlue`)**: Given a semi-transitive orientation `D` with
   the apex `.inr (.inr ())` as a source, every cycle vertex `i : Fin (2 * k + 1)` is exclusively
   either red (both shadow neighbors `i - 1` and `i + 1` point into `.inl i`) or blue (`.inl i`
   points to both shadow neighbors `i - 1` and `i + 1`).
2. **Properties (1)–(3)**:
   - Property (1) (`adj_of_isBlue_of_isRed`): every cycle edge between a blue vertex `b` and a red
     vertex `r` is oriented `.inl b → .inl r`.
   - Property (2) (`isBlue_and_isRed_of_adj_adj`, `isBlue_and_isRed_of_adj_adj_reverse`): any
     directed `2`-path along the cycle forces its endpoints to be blue and red respectively.
   - Property (3) (`even_of_isRed_interval`, `even_of_isBlue_interval`): any maximal monochromatic
     block between two opposite-colored endpoints on the cycle has odd size, i.e., the span `m`
     between matching endpoints is even (via arc reversal `D.reverse` for the blue-end case).
3. **Pattern-parity contradiction and main corollaries**: Combining Property (2) with parity
   induction yields an even-length maximal monochromatic block, contradicting the odd length of
   `C_{2k+1}` for all supergraphs `M` of `mycielski (cycleGraph (2 * k + 1))` forbidding
   apex-to-original and matching original-to-shadow edges
   (`not_isSemiTransitive_of_mycielski_cycleGraph_odd_le`), specializing immediately to both
   `mycielski (cycleGraph (2 * k + 1))` and `extMycielski (cycleGraph (2 * k + 1))`.

## Main declarations

- `IsRed`, `IsBlue`, `isRed_reverse_iff`, `isBlue_reverse_iff`
- `isRed_or_isBlue_of_isSource`, `not_isRed_and_isBlue`
- `adj_of_isBlue_of_isRed`, `isBlue_and_isRed_of_adj_adj`,
  `isBlue_and_isRed_of_adj_adj_reverse`, `even_of_isRed_interval`, `even_of_isBlue_interval`
- `not_isSemiTransitive_of_mycielski_cycleGraph_odd_le`,
  `not_isSemiTransitive_mycielski_cycleGraph_odd`,
  `not_isSemiTransitive_extMycielski_cycleGraph_odd`

## Source correspondence

- `main.tex` (`arXiv:2408.05066`, Section 2):
  - Theorem 4 (`\label{ext-Mys-odd-cycle-thm}`, lines 198–222): `IsRed`, `IsBlue`,
    `isRed_or_isBlue_of_isSource`, `adj_of_isBlue_of_isRed`, `isBlue_and_isRed_of_adj_adj`,
    `isBlue_and_isRed_of_adj_adj_reverse`, `even_of_isRed_interval`, `even_of_isBlue_interval`,
    `not_isSemiTransitive_of_mycielski_cycleGraph_odd_le`,
    `not_isSemiTransitive_mycielski_cycleGraph_odd`.
  - Remark 5 (lines 224–226): `not_isSemiTransitive_extMycielski_cycleGraph_odd`.
-/

public section

namespace Papers.arxiv_2408_05066

open Function
open scoped Fin.NatCast

section CycleArithmetic

private lemma two_lt_odd {k : ℕ} (hk : 1 ≤ k) : 2 < 2 * k + 1 := by omega

private lemma one_lt_odd {k : ℕ} (hk : 1 ≤ k) : 1 < 2 * k + 1 := by omega

private lemma natCast_ne_zero_fin {k d : ℕ} (hd0 : 0 < d) (hd : d < 2 * k + 1) :
    (d : Fin (2 * k + 1)) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt hd] at hv
  omega

private lemma add_one_add_one_eq_add_two {k : ℕ} (i : Fin (2 * k + 1)) :
    (i + 1) + 1 = i + 2 := by
  have h11 : (1 : Fin (2 * k + 1)) + 1 = 2 := by
    calc (1 : Fin (2 * k + 1)) + 1
        = ((1 : ℕ) : Fin (2 * k + 1)) + ((1 : ℕ) : Fin (2 * k + 1)) := by simp
      _ = ((1 + 1 : ℕ) : Fin (2 * k + 1)) := (Nat.cast_add 1 1).symm
      _ = 2 := by simp
  rw [add_assoc, h11]

private lemma add_two_sub_one_eq_add_one {k : ℕ} (i : Fin (2 * k + 1)) :
    (i + 2) - 1 = i + 1 := by
  rw [← add_one_add_one_eq_add_two, add_sub_cancel_right]

private lemma add_natCast_ne_add_natCast {k a b : ℕ} (i : Fin (2 * k + 1))
    (hab : a < b) (hdiff : b - a < 2 * k + 1) :
    i + (a : Fin (2 * k + 1)) ≠ i + (b : Fin (2 * k + 1)) := by
  intro h
  have hcast : (a : Fin (2 * k + 1)) = (b : Fin (2 * k + 1)) := add_left_cancel h
  have hba : b = a + (b - a) := (Nat.add_sub_of_le hab.le).symm
  rw [hba, Nat.cast_add] at hcast
  exact natCast_ne_zero_fin (by omega) hdiff (left_eq_add.mp hcast)

private lemma sub_one_ne_add_one_fin {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k + 1)) :
    i - 1 ≠ i + 1 := by
  intro h
  have hadd := congrArg (· + 1) h
  rw [sub_add_cancel, add_one_add_one_eq_add_two] at hadd
  have h2 : ((2 : ℕ) : Fin (2 * k + 1)) = 0 := by
    rw [Nat.cast_ofNat]
    exact left_eq_add.mp hadd
  exact natCast_ne_zero_fin (by decide) (two_lt_odd hk) h2

private lemma ne_add_one_fin {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k + 1)) : i ≠ i + 1 := by
  simpa using add_natCast_ne_add_natCast i (a := 0) (b := 1) (by decide) (one_lt_odd hk)

private lemma add_one_ne_add_two_fin {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k + 1)) :
    i + 1 ≠ i + 2 := by
  simpa using add_natCast_ne_add_natCast i (a := 1) (b := 2) (by decide) (one_lt_odd hk)

private lemma ne_add_two_fin {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k + 1)) : i ≠ i + 2 := by
  simpa using add_natCast_ne_add_natCast i (a := 0) (b := 2) (by decide) (two_lt_odd hk)

private lemma fin_add_nat_add {k : ℕ} (i : Fin (2 * k + 1)) (a b : ℕ) :
    i + (a : Fin (2 * k + 1)) + (b : Fin (2 * k + 1)) =
      i + ((a + b : ℕ) : Fin (2 * k + 1)) := by
  rw [add_assoc, Nat.cast_add]

private lemma fin_add_nat_add_one {k : ℕ} (i : Fin (2 * k + 1)) (a : ℕ) :
    i + (a : Fin (2 * k + 1)) + 1 = i + ((a + 1 : ℕ) : Fin (2 * k + 1)) := by
  rw [add_assoc, Nat.cast_add, Nat.cast_one]

private lemma fin_add_nat_sub_one {k : ℕ} (i : Fin (2 * k + 1)) {a : ℕ} (ha : 1 ≤ a) :
    i + (a : Fin (2 * k + 1)) - 1 = i + ((a - 1 : ℕ) : Fin (2 * k + 1)) := by
  have heq : a = a - 1 + 1 := (Nat.sub_add_cancel ha).symm
  conv_lhs => rw [heq, ← fin_add_nat_add_one, add_sub_cancel_right]

private lemma add_two_mul_add_one {k : ℕ} (i : Fin (2 * k + 1)) :
    i + ((2 * k + 1 : ℕ) : Fin (2 * k + 1)) = i := by
  simp

private lemma add_two_mul_add_two {k : ℕ} (i : Fin (2 * k + 1)) :
    i + ((2 * k + 2 : ℕ) : Fin (2 * k + 1)) = i + 1 := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.cast_add, Fin.natCast_self, zero_add,
    Nat.cast_one]

private lemma cycleGraph_adj_add_one {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k + 1)) :
    (SimpleGraph.cycleGraph (2 * k + 1)).Adj i (i + 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  right
  rw [add_sub_cancel_left]
  simp [one_lt_odd hk]

private lemma cycleGraph_adj_add_one_add_one {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k + 1)) :
    (SimpleGraph.cycleGraph (2 * k + 1)).Adj (i + 1) (i + 2) := by
  rw [← add_one_add_one_eq_add_two]
  exact cycleGraph_adj_add_one hk (i + 1)

private lemma cycleGraph_adj_sub_one {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k + 1)) :
    (SimpleGraph.cycleGraph (2 * k + 1)).Adj i (i - 1) := by
  simpa [sub_add_cancel] using (cycleGraph_adj_add_one hk (i - 1)).symm

private lemma cycleGraph_adj_eq_sub_or_add {k : ℕ} {b r : Fin (2 * k + 1)}
    (hbr : (SimpleGraph.cycleGraph (2 * k + 1)).Adj b r) : r = b - 1 ∨ r = b + 1 := by
  rw [SimpleGraph.cycleGraph_adj'] at hbr
  rcases hbr with h | h
  · have hlt : 1 < 2 * k + 1 := by have := (b - r).isLt; omega
    have h1 : b - r = 1 := Fin.ext (by rw [h, Fin.val_one']; exact (Nat.mod_eq_of_lt hlt).symm)
    left
    have hsum : r + 1 = b := by
      calc r + 1 = r + (b - r) := congrArg (r + ·) h1.symm
        _ = b := add_sub_cancel r b
    exact eq_sub_of_add_eq hsum
  · have hlt : 1 < 2 * k + 1 := by have := (r - b).isLt; omega
    have h1 : r - b = 1 := Fin.ext (by rw [h, Fin.val_one']; exact (Nat.mod_eq_of_lt hlt).symm)
    right
    calc r = (r - b) + b := (sub_add_cancel r b).symm
      _ = 1 + b := congrArg (· + b) h1
      _ = b + 1 := add_comm 1 b

private lemma injective_apex_shad_orig_shad {α : Type*} (i u v : α) (huv : u ≠ v) :
    Injective ![(.inr (.inr ()) : α ⊕ α ⊕ Unit), .inr (.inl u), .inl i, .inr (.inl v)] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

private lemma injective_apex_shad_orig_orig_shad {α : Type*} (b r : α) (hbr : b ≠ r) :
    Injective
      ![(.inr (.inr ()) : α ⊕ α ⊕ Unit), .inr (.inl b), .inl r, .inl b, .inr (.inl r)] := by
  intro a b' hab
  fin_cases a <;> fin_cases b' <;> simp_all

private lemma injective_shad_orig3 {α : Type*} (u a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Injective ![(.inr (.inl u) : α ⊕ α ⊕ Unit), .inl a, .inl b, .inl c] := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all

private lemma injective_orig3_shad {α : Type*} (a b c u : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Injective ![(.inl a : α ⊕ α ⊕ Unit), .inl b, .inl c, .inr (.inl u)] := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all

private lemma injective_orig2_shad_orig {α : Type*} (a b u c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Injective ![(.inl a : α ⊕ α ⊕ Unit), .inl b, .inr (.inl u), .inl c] := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all

end CycleArithmetic

section RedBlueColoring

/-- A vertex `i` of `C_N` is *red* in an orientation `D` of a Mycielskian supergraph when both
adjacent shadow vertices `(i - 1)'` and `(i + 1)'` point into `.inl i`. -/
def IsRed {N : ℕ} [NeZero N] (D : Digraph (Fin N ⊕ Fin N ⊕ Unit)) (i : Fin N) : Prop :=
  D.Adj (.inr (.inl (i - 1))) (.inl i) ∧ D.Adj (.inr (.inl (i + 1))) (.inl i)

/-- Definitional unfolding of `IsRed`. -/
lemma isRed_def {N : ℕ} [NeZero N] (D : Digraph (Fin N ⊕ Fin N ⊕ Unit)) (i : Fin N) :
    IsRed D i =
      (D.Adj (.inr (.inl (i - 1))) (.inl i) ∧ D.Adj (.inr (.inl (i + 1))) (.inl i)) := by rfl

/-- Characterization of `IsRed`. -/
@[grind =] theorem isRed_iff {N : ℕ} [NeZero N] (D : Digraph (Fin N ⊕ Fin N ⊕ Unit)) (i : Fin N) :
    IsRed D i ↔
      D.Adj (.inr (.inl (i - 1))) (.inl i) ∧ D.Adj (.inr (.inl (i + 1))) (.inl i) := .rfl

/-- A vertex `i` of `C_N` is *blue* in an orientation `D` of a Mycielskian supergraph when
`.inl i` points to both adjacent shadow vertices `(i - 1)'` and `(i + 1)'`. -/
def IsBlue {N : ℕ} [NeZero N] (D : Digraph (Fin N ⊕ Fin N ⊕ Unit)) (i : Fin N) : Prop :=
  D.Adj (.inl i) (.inr (.inl (i - 1))) ∧ D.Adj (.inl i) (.inr (.inl (i + 1)))

/-- Definitional unfolding of `IsBlue`. -/
lemma isBlue_def {N : ℕ} [NeZero N] (D : Digraph (Fin N ⊕ Fin N ⊕ Unit)) (i : Fin N) :
    IsBlue D i =
      (D.Adj (.inl i) (.inr (.inl (i - 1))) ∧ D.Adj (.inl i) (.inr (.inl (i + 1)))) := by rfl

/-- Characterization of `IsBlue`. -/
@[grind =] theorem isBlue_iff {N : ℕ} [NeZero N] (D : Digraph (Fin N ⊕ Fin N ⊕ Unit))
    (i : Fin N) :
    IsBlue D i ↔
      D.Adj (.inl i) (.inr (.inl (i - 1))) ∧ D.Adj (.inl i) (.inr (.inl (i + 1))) := .rfl

/-- Reversing all arcs swaps `IsRed` and `IsBlue`: a vertex is red in `D.reverse` iff it is blue
in `D`. -/
@[simp] theorem isRed_reverse_iff {N : ℕ} [NeZero N]
    (D : Digraph (Fin N ⊕ Fin N ⊕ Unit)) (i : Fin N) :
    IsRed D.reverse i ↔ IsBlue D i := by
  simp [isRed_iff, isBlue_iff, Digraph.reverse_adj]

/-- Reversing all arcs swaps `IsBlue` and `IsRed`: a vertex is blue in `D.reverse` iff it is red
in `D`. -/
@[simp] theorem isBlue_reverse_iff {N : ℕ} [NeZero N]
    (D : Digraph (Fin N ⊕ Fin N ⊕ Unit)) (i : Fin N) :
    IsBlue D.reverse i ↔ IsRed D i := by
  simp [isRed_iff, isBlue_iff, Digraph.reverse_adj]

/-- In any oriented digraph `D`, no vertex is simultaneously red and blue. -/
theorem not_isRed_and_isBlue {N : ℕ} [NeZero N] {D : Digraph (Fin N ⊕ Fin N ⊕ Unit)}
    (hDo : D.IsOriented) (i : Fin N) : ¬ (IsRed D i ∧ IsBlue D i) := by
  rintro ⟨hr, hb⟩
  exact hDo hr.1 hb.1

private lemma adj_apex_shad_of_isSource {k : ℕ}
    {M : SimpleGraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hle : mycielski (SimpleGraph.cycleGraph (2 * k + 1)) ≤ M)
    {D : Digraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hDM : D.IsOrientationOf M) (hsrc : D.IsSource (.inr (.inr ()))) (j : Fin (2 * k + 1)) :
    D.Adj (.inr (.inr ())) (.inr (.inl j)) := by
  have hadjM : M.Adj (.inr (.inr ())) (.inr (.inl j)) :=
    hle (mycielski_adj_inr_inr_inr_inl (SimpleGraph.cycleGraph (2 * k + 1)) j)
  exact (hDM.adj_or_adj_of_adj hadjM).resolve_right (hsrc.not_adj (.inr (.inl j)))

/-- In any semi-transitive orientation `D` of a supergraph `M` of `μ(C_{2k+1})` (`k ≥ 1`) with
the apex `.inr (.inr ())` as a source and no apex-to-original edges in `M`, every vertex `i` is
either red or blue. -/
theorem isRed_or_isBlue_of_isSource {k : ℕ} (hk : 1 ≤ k)
    {M : SimpleGraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hle : mycielski (SimpleGraph.cycleGraph (2 * k + 1)) ≤ M)
    (hno_x : ∀ i : Fin (2 * k + 1), ¬ M.Adj (.inr (.inr ())) (.inl i))
    {D : Digraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hDM : D.IsOrientationOf M) (hDst : IsSemiTransitiveDigraph D)
    (hsrc : D.IsSource (.inr (.inr ()))) (i : Fin (2 * k + 1)) :
    IsRed D i ∨ IsBlue D i := by
  have hM_sub : M.Adj (.inr (.inl (i - 1))) (.inl i) :=
    hle ((mycielski_adj_inr_inl_inl _ (i - 1) i).mpr (cycleGraph_adj_sub_one hk i).symm)
  have hM_add : M.Adj (.inr (.inl (i + 1))) (.inl i) :=
    hle ((mycielski_adj_inr_inl_inl _ (i + 1) i).mpr (cycleGraph_adj_add_one hk i).symm)
  have hne : i - 1 ≠ i + 1 := sub_one_ne_add_one_fin hk i
  have no_mixed : ∀ u v : Fin (2 * k + 1), u ≠ v →
      D.Adj (.inr (.inl u)) (.inl i) → D.Adj (.inl i) (.inr (.inl v)) → False := by
    intro u v huv hu hv
    let w : Fin 4 → Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit :=
      ![.inr (.inr ()), .inr (.inl u), .inl i, .inr (.inl v)]
    have hwinj := injective_apex_shad_orig_shad i u v huv
    have hwstep : ∀ r : Fin 3, D.Adj (w r.castSucc) (w r.succ) := by
      rintro ⟨_ | _ | _ | _, hr⟩
      · exact adj_apex_shad_of_isSource hle hDM hsrc u
      · exact hu
      · exact hv
      · omega
    have hwshort : D.Adj (w 0) (w (Fin.last 3)) := adj_apex_shad_of_isSource hle hDM hsrc v
    have hadj02 : D.Adj (w 0) (w 2) :=
      hDst.adj_of_path (k := 3) (by decide) hwinj hwstep hwshort (by decide)
    exact hno_x i (hDM.adj_of_adj hadj02)
  rcases hDM.adj_or_adj_of_adj hM_sub with hsub_in | hsub_out
  · rcases hDM.adj_or_adj_of_adj hM_add with hadd_in | hadd_out
    · exact .inl ⟨hsub_in, hadd_in⟩
    · exact (no_mixed (i - 1) (i + 1) hne hsub_in hadd_out).elim
  · rcases hDM.adj_or_adj_of_adj hM_add with hadd_in | hadd_out
    · exact (no_mixed (i + 1) (i - 1) hne.symm hadd_in hsub_out).elim
    · exact .inr ⟨hsub_out, hadd_out⟩

end RedBlueColoring

section Properties

/-- Whenever a blue vertex `b` and a red vertex `r` are adjacent in `C_{2k+1}`, the edge is
oriented `.inl b → .inl r`. -/
theorem adj_of_isBlue_of_isRed {k : ℕ}
    {M : SimpleGraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hle : mycielski (SimpleGraph.cycleGraph (2 * k + 1)) ≤ M)
    (hno_x : ∀ i : Fin (2 * k + 1), ¬ M.Adj (.inr (.inr ())) (.inl i))
    {D : Digraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hDM : D.IsOrientationOf M) (hDst : IsSemiTransitiveDigraph D)
    (hsrc : D.IsSource (.inr (.inr ())))
    {b r : Fin (2 * k + 1)} (hbr : (SimpleGraph.cycleGraph (2 * k + 1)).Adj b r)
    (hb : IsBlue D b) (hr : IsRed D r) :
    D.Adj (.inl b) (.inl r) := by
  have hM_br : M.Adj (.inl b) (.inl r) := hle ((mycielski_adj_inl_inl _ b r).mpr hbr)
  refine (hDM.adj_or_adj_of_adj hM_br).resolve_right fun hrb ↦ ?_
  have hsb_r : D.Adj (.inr (.inl b)) (.inl r) := by
    rcases cycleGraph_adj_eq_sub_or_add hbr.symm with h | h <;> rw [h]
    · exact hr.1
    · exact hr.2
  have hob_sr : D.Adj (.inl b) (.inr (.inl r)) := by
    rcases cycleGraph_adj_eq_sub_or_add hbr with h | h <;> rw [h]
    · exact hb.1
    · exact hb.2
  let w : Fin 5 → Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit :=
    ![.inr (.inr ()), .inr (.inl b), .inl r, .inl b, .inr (.inl r)]
  have hwinj := injective_apex_shad_orig_orig_shad b r hbr.ne
  have hwstep : ∀ j : Fin 4, D.Adj (w j.castSucc) (w j.succ) := by
    rintro ⟨_ | _ | _ | _ | _, hj⟩
    · exact adj_apex_shad_of_isSource hle hDM hsrc b
    · exact hsb_r
    · exact hrb
    · exact hob_sr
    · omega
  have hwshort : D.Adj (w 0) (w (Fin.last 4)) := adj_apex_shad_of_isSource hle hDM hsrc r
  have hadj02 : D.Adj (w 0) (w 2) :=
    hDst.adj_of_path (k := 4) (by decide) hwinj hwstep hwshort (by decide)
  exact hno_x r (hDM.adj_of_adj hadj02)

/-- In any semi-transitive orientation `E` of `M` where every cycle vertex is red or blue and no
matching `(.inl j, .inr (.inl j))` edges exist in `M`, a directed `2`-path
`.inl i → .inl (i + 1) → .inl (i + 2)` forces `i` to be blue and `i + 2` to be red. -/
theorem isBlue_and_isRed_of_adj_adj {k : ℕ} (hk : 1 ≤ k)
    {M : SimpleGraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hle : mycielski (SimpleGraph.cycleGraph (2 * k + 1)) ≤ M)
    (hno_self : ∀ i : Fin (2 * k + 1), ¬ M.Adj (.inl i) (.inr (.inl i)))
    {E : Digraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hEM : E.IsOrientationOf M) (hEst : IsSemiTransitiveDigraph E)
    (hdich : ∀ j : Fin (2 * k + 1), IsRed E j ∨ IsBlue E j)
    {i : Fin (2 * k + 1)}
    (h1 : E.Adj (.inl i) (.inl (i + 1))) (h2 : E.Adj (.inl (i + 1)) (.inl (i + 2))) :
    IsBlue E i ∧ IsRed E (i + 2) := by
  have h01 : i ≠ i + 1 := ne_add_one_fin hk i
  have h02 : i ≠ i + 2 := ne_add_two_fin hk i
  have h12 : i + 1 ≠ i + 2 := add_one_ne_add_two_fin hk i
  refine ⟨?_, ?_⟩
  · refine (hdich i).resolve_left fun hri ↦ ?_
    have hsi_i : E.Adj (.inr (.inl (i + 1))) (.inl i) := hri.2
    have hM_si_i2 : M.Adj (.inr (.inl (i + 1))) (.inl (i + 2)) :=
      hle ((mycielski_adj_inr_inl_inl _ (i + 1) (i + 2)).mpr
        (cycleGraph_adj_add_one_add_one hk i))
    rcases hEM.adj_or_adj_of_adj hM_si_i2 with hshort | hcyc
    · let w : Fin 4 → Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit :=
        ![.inr (.inl (i + 1)), .inl i, .inl (i + 1), .inl (i + 2)]
      have hwinj := injective_shad_orig3 (i + 1) i (i + 1) (i + 2) h01 h02 h12
      have hwstep : ∀ r : Fin 3, E.Adj (w r.castSucc) (w r.succ) := by
        rintro ⟨_ | _ | _ | _, hr⟩
        · exact hsi_i
        · exact h1
        · exact h2
        · omega
      have hadj02 : E.Adj (w 0) (w 2) :=
        hEst.adj_of_path (k := 3) (by decide) hwinj hwstep hshort (by decide)
      exact hno_self (i + 1) (hEM.adj_of_adj hadj02).symm
    · have hloop : Relation.TransGen E.Adj (.inr (.inl (i + 1))) (.inr (.inl (i + 1))) :=
        (((Relation.TransGen.single hsi_i).tail h1).tail h2).tail hcyc
      exact hEst.isAcyclic (.inr (.inl (i + 1))) hloop
  · refine (hdich (i + 2)).resolve_right fun hbi2 ↦ ?_
    have hi2_si : E.Adj (.inl (i + 2)) (.inr (.inl (i + 1))) := by
      have h := hbi2.1
      rwa [add_two_sub_one_eq_add_one] at h
    have hM_i_si : M.Adj (.inl i) (.inr (.inl (i + 1))) :=
      hle ((mycielski_adj_inl_inr_inl _ i (i + 1)).mpr (cycleGraph_adj_add_one hk i))
    rcases hEM.adj_or_adj_of_adj hM_i_si with hshort | hcyc
    · let w : Fin 4 → Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit :=
        ![.inl i, .inl (i + 1), .inl (i + 2), .inr (.inl (i + 1))]
      have hwinj := injective_orig3_shad i (i + 1) (i + 2) (i + 1) h01 h02 h12
      have hwstep : ∀ r : Fin 3, E.Adj (w r.castSucc) (w r.succ) := by
        rintro ⟨_ | _ | _ | _, hr⟩
        · exact h1
        · exact h2
        · exact hi2_si
        · omega
      have hadj13 : E.Adj (w 1) (w 3) :=
        hEst.adj_of_path (k := 3) (by decide) hwinj hwstep hshort (by decide)
      exact hno_self (i + 1) (hEM.adj_of_adj hadj13)
    · have hloop : Relation.TransGen E.Adj (.inl i) (.inl i) :=
        (((Relation.TransGen.single h1).tail h2).tail hi2_si).tail hcyc
      exact hEst.isAcyclic (.inl i) hloop

/-- A reversed directed `2`-path `.inl (i + 2) → .inl (i + 1) → .inl i` forces `i + 2` to be
blue and `i` to be red, derived directly via `E.reverse`. -/
theorem isBlue_and_isRed_of_adj_adj_reverse {k : ℕ} (hk : 1 ≤ k)
    {M : SimpleGraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hle : mycielski (SimpleGraph.cycleGraph (2 * k + 1)) ≤ M)
    (hno_self : ∀ i : Fin (2 * k + 1), ¬ M.Adj (.inl i) (.inr (.inl i)))
    {E : Digraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hEM : E.IsOrientationOf M) (hEst : IsSemiTransitiveDigraph E)
    (hdich : ∀ j : Fin (2 * k + 1), IsRed E j ∨ IsBlue E j)
    {i : Fin (2 * k + 1)}
    (h1 : E.Adj (.inl (i + 2)) (.inl (i + 1))) (h2 : E.Adj (.inl (i + 1)) (.inl i)) :
    IsBlue E (i + 2) ∧ IsRed E i := by
  have hdich_rev : ∀ j : Fin (2 * k + 1), IsRed E.reverse j ∨ IsBlue E.reverse j := by
    intro j
    simpa [or_comm] using hdich j
  have hres := isBlue_and_isRed_of_adj_adj hk hle hno_self
    (Digraph.isOrientationOf_reverse_iff.mpr hEM) hEst.reverse hdich_rev h2 h1
  simpa [and_comm] using hres

private lemma step_backward_of_path_shortcut {k : ℕ} (hk : 1 ≤ k)
    {M : SimpleGraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hno_self : ∀ i : Fin (2 * k + 1), ¬ M.Adj (.inl i) (.inr (.inl i)))
    {E : Digraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hEM : E.IsOrientationOf M) (hEst : IsSemiTransitiveDigraph E)
    (hle : mycielski (SimpleGraph.cycleGraph (2 * k + 1)) ≤ M)
    (j : Fin (2 * k + 1))
    (hshort : E.Adj (.inl (j + 1)) (.inl j))
    (h2 : E.Adj (.inl (j + 2)) (.inr (.inl (j + 1))))
    (h3 : E.Adj (.inr (.inl (j + 1))) (.inl j)) :
    E.Adj (.inl (j + 2)) (.inl (j + 1)) := by
  have hM : M.Adj (.inl (j + 1)) (.inl (j + 2)) :=
    hle ((mycielski_adj_inl_inl _ (j + 1) (j + 2)).mpr (cycleGraph_adj_add_one_add_one hk j))
  refine (hEM.adj_or_adj_of_adj hM).resolve_left fun h12 ↦ ?_
  let w : Fin 4 → Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit :=
    ![.inl (j + 1), .inl (j + 2), .inr (.inl (j + 1)), .inl j]
  have hwinj := injective_orig2_shad_orig (j + 1) (j + 2) (j + 1) j
    (add_one_ne_add_two_fin hk j) (ne_add_one_fin hk j).symm (ne_add_two_fin hk j).symm
  have hwstep : ∀ r : Fin 3, E.Adj (w r.castSucc) (w r.succ) := by
    rintro ⟨_ | _ | _ | _, hr⟩
    · exact h12
    · exact h2
    · exact h3
    · omega
  have hadj02 : E.Adj (w 0) (w 2) :=
    hEst.adj_of_path (k := 3) (by decide) hwinj hwstep hshort (by decide)
  exact hno_self (j + 1) (hEM.adj_of_adj hadj02)

/-- If `i` and `i + (m : Fin (2 * k + 1))` are red and all strictly intermediate vertices
`i + (t : Fin (2 * k + 1))` (`1 ≤ t < m`) are blue (`2 ≤ m ≤ 2 * k + 1`), then `m` is even. -/
theorem even_of_isRed_interval {k : ℕ} (hk : 1 ≤ k)
    {M : SimpleGraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hle : mycielski (SimpleGraph.cycleGraph (2 * k + 1)) ≤ M)
    (hno_self : ∀ i : Fin (2 * k + 1), ¬ M.Adj (.inl i) (.inr (.inl i)))
    {E : Digraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hEM : E.IsOrientationOf M) (hEst : IsSemiTransitiveDigraph E)
    (hdich : ∀ j : Fin (2 * k + 1), IsRed E j ∨ IsBlue E j)
    (hp1 : ∀ b r : Fin (2 * k + 1),
      (SimpleGraph.cycleGraph (2 * k + 1)).Adj b r →
      IsBlue E b → IsRed E r → E.Adj (.inl b) (.inl r))
    {i : Fin (2 * k + 1)} {m : ℕ} (hm2 : 2 ≤ m) (hm_le : m ≤ 2 * k + 1)
    (hstart : IsRed E i) (hend : IsRed E (i + (m : Fin (2 * k + 1))))
    (hmid : ∀ t : ℕ, 1 ≤ t → t < m → IsBlue E (i + (t : Fin (2 * k + 1)))) :
    Even m := by
  rcases eq_or_lt_of_le hm2 with rfl | hm3
  · exact even_two
  · have hb1 : IsBlue E (i + 1) := by simpa using hmid 1 le_rfl (by omega)
    have hbm1 : IsBlue E (i + ((m - 1 : ℕ) : Fin (2 * k + 1))) :=
      hmid (m - 1) (by omega) (by omega)
    have h1_0 : E.Adj (.inl (i + 1)) (.inl i) :=
      hp1 (i + 1) i (cycleGraph_adj_add_one hk i).symm hb1 hstart
    have hm1_m : E.Adj (.inl (i + ((m - 1 : ℕ) : Fin (2 * k + 1))))
        (.inl (i + (m : Fin (2 * k + 1)))) := by
      have hadj : (SimpleGraph.cycleGraph (2 * k + 1)).Adj
          (i + ((m - 1 : ℕ) : Fin (2 * k + 1))) (i + (m : Fin (2 * k + 1))) := by
        have heq : i + (m : Fin (2 * k + 1)) =
            i + ((m - 1 : ℕ) : Fin (2 * k + 1)) + 1 := by
          rw [fin_add_nat_add_one, Nat.sub_add_cancel (by omega)]
        rw [heq]
        exact cycleGraph_adj_add_one hk _
      exact hp1 _ _ hadj hbm1 hend
    have h2_1 : E.Adj (.inl (i + 2)) (.inl (i + 1)) := by
      have hb2 : IsBlue E (i + 2) := by simpa using hmid 2 (by decide) (by omega)
      have hb2_adj : E.Adj (.inl (i + 2)) (.inr (.inl (i + 1))) := by
        have h := hb2.1
        rwa [add_two_sub_one_eq_add_one] at h
      exact step_backward_of_path_shortcut hk hno_self hEM hEst hle i h1_0 hb2_adj hstart.2
    have hm2_m1 : E.Adj (.inl (i + ((m - 2 : ℕ) : Fin (2 * k + 1))))
        (.inl (i + ((m - 1 : ℕ) : Fin (2 * k + 1)))) := by
      have hbm2 : IsBlue E (i + ((m - 2 : ℕ) : Fin (2 * k + 1))) :=
        hmid (m - 2) (by omega) (by omega)
      let j : Fin (2 * k + 1) := i + ((m - 2 : ℕ) : Fin (2 * k + 1))
      have hj1 : j + 1 = i + ((m - 1 : ℕ) : Fin (2 * k + 1)) := by
        dsimp only [j]
        rw [fin_add_nat_add_one, show m - 2 + 1 = m - 1 by omega]
      have hj2 : j + 2 = i + (m : Fin (2 * k + 1)) := by
        dsimp only [j]
        have h2 : (2 : Fin (2 * k + 1)) = ((2 : ℕ) : Fin (2 * k + 1)) := by norm_num
        rw [h2, fin_add_nat_add, show m - 2 + 2 = m by omega]
      have hend1 : E.Adj (.inr (.inl (j + 1))) (.inl (j + 2)) := by
        have h := hend.1
        rwa [fin_add_nat_sub_one i (by omega), ← hj1, ← hj2] at h
      have hbm2_2 : E.Adj (.inl j) (.inr (.inl (j + 1))) := hbm2.2
      have hm1_m' : E.Adj (.inl (j + 1)) (.inl (j + 2)) := by rwa [hj1, hj2]
      have hM : M.Adj (.inl j) (.inl (j + 1)) :=
        hle ((mycielski_adj_inl_inl _ j (j + 1)).mpr (cycleGraph_adj_add_one hk j))
      rw [← hj1]
      refine (hEM.adj_or_adj_of_adj hM).resolve_right fun h10 ↦ ?_
      let w : Fin 4 → Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit :=
        ![.inl (j + 1), .inl j, .inr (.inl (j + 1)), .inl (j + 2)]
      have hwinj := injective_orig2_shad_orig (j + 1) j (j + 1) (j + 2)
        (ne_add_one_fin hk j).symm (add_one_ne_add_two_fin hk j) (ne_add_two_fin hk j)
      have hwstep : ∀ r : Fin 3, E.Adj (w r.castSucc) (w r.succ) := by
        rintro ⟨_ | _ | _ | _, hr⟩
        · exact h10
        · exact hbm2_2
        · exact hend1
        · omega
      have hadj02 : E.Adj (w 0) (w 2) :=
        hEst.adj_of_path (k := 3) (by decide) hwinj hwstep hm1_m' (by decide)
      exact hno_self (j + 1) (hEM.adj_of_adj hadj02)
    have hchain : ∀ t : ℕ, 2 ≤ t → t ≤ m - 1 →
        (Even t → E.Adj (.inl (i + (t : Fin (2 * k + 1))))
          (.inl (i + ((t - 1 : ℕ) : Fin (2 * k + 1))))) ∧
        (Odd t → E.Adj (.inl (i + ((t - 1 : ℕ) : Fin (2 * k + 1))))
          (.inl (i + (t : Fin (2 * k + 1))))) := by
      intro t ht2
      induction t with
      | zero => omega
      | succ t ih =>
        intro htm1
        rcases eq_or_lt_of_le ht2 with h2 | ht3
        · have ht1 : t = 1 := by omega
          subst ht1
          refine ⟨fun _ ↦ by simpa using h2_1, fun ho ↦ ?_⟩
          exact absurd ho (by decide)
        · have htm2 : 2 ≤ t := by omega
          have ih' := ih htm2 (by omega)
          have hblue_tm1 : IsBlue E (i + ((t - 1 : ℕ) : Fin (2 * k + 1))) :=
            hmid (t - 1) (by omega) (by omega)
          have hblue_tp1 : IsBlue E (i + ((t + 1 : ℕ) : Fin (2 * k + 1))) :=
            hmid (t + 1) (by omega) (by omega)
          let j : Fin (2 * k + 1) := i + ((t - 1 : ℕ) : Fin (2 * k + 1))
          have hj1 : j + 1 = i + (t : Fin (2 * k + 1)) := by
            dsimp only [j]
            rw [fin_add_nat_add_one, Nat.sub_add_cancel (by omega)]
          have hj2 : j + 2 = i + ((t + 1 : ℕ) : Fin (2 * k + 1)) := by
            dsimp only [j]
            have h2 : (2 : Fin (2 * k + 1)) = ((2 : ℕ) : Fin (2 * k + 1)) := by norm_num
            rw [h2, fin_add_nat_add, show t - 1 + 2 = t + 1 by omega]
          have hM12 : M.Adj (.inl (j + 1)) (.inl (j + 2)) :=
            hle ((mycielski_adj_inl_inl _ (j + 1) (j + 2)).mpr
              (cycleGraph_adj_add_one_add_one hk j))
          have hfwd : Even t → E.Adj (.inl (i + (t : Fin (2 * k + 1))))
              (.inl (i + ((t + 1 : ℕ) : Fin (2 * k + 1)))) := by
            intro he
            have hp : E.Adj (.inl (j + 1)) (.inl j) := by simpa [hj1] using ih'.1 he
            rw [← hj1, ← hj2]
            refine (hEM.adj_or_adj_of_adj hM12).resolve_right fun hrev ↦ ?_
            have hred_j := (isBlue_and_isRed_of_adj_adj_reverse hk hle hno_self hEM hEst hdich
              hrev hp).2
            exact not_isRed_and_isBlue hEst.isOriented j ⟨hred_j, hblue_tm1⟩
          have hbwd : Odd t → E.Adj (.inl (i + ((t + 1 : ℕ) : Fin (2 * k + 1))))
              (.inl (i + (t : Fin (2 * k + 1)))) := by
            intro ho
            have hp : E.Adj (.inl j) (.inl (j + 1)) := by simpa [hj1] using ih'.2 ho
            rw [← hj1, ← hj2]
            refine (hEM.adj_or_adj_of_adj hM12).resolve_left fun hfwd_adj ↦ ?_
            have hred_j2 := (isBlue_and_isRed_of_adj_adj hk hle hno_self hEM hEst hdich
              hp hfwd_adj).2
            rw [hj2] at hred_j2
            exact not_isRed_and_isBlue hEst.isOriented (i + ((t + 1 : ℕ) : Fin (2 * k + 1)))
              ⟨hred_j2, hblue_tp1⟩
          refine ⟨fun he_succ ↦ ?_, fun ho_succ ↦ ?_⟩
          · have ho : Odd t := by
              rw [Nat.even_add_one, Nat.not_even_iff_odd] at he_succ
              exact he_succ
            simpa using hbwd ho
          · have he : Even t := by
              rw [Nat.odd_add_one, Nat.not_odd_iff_even] at ho_succ
              exact ho_succ
            simpa using hfwd he
    by_contra hodd
    have ho : Odd m := Nat.not_even_iff_odd.mp hodd
    have he_m1 : Even (m - 1) := by
      obtain ⟨r, rfl⟩ := ho
      exact ⟨r, by omega⟩
    have hcontra := (hchain (m - 1) (by omega) le_rfl).1 he_m1
    have hm_sub : (m - 1 : ℕ) - 1 = m - 2 := by omega
    rw [hm_sub] at hcontra
    exact hEst.isOriented hcontra hm2_m1

/-- If `i` and `i + (m : Fin (2 * k + 1))` are blue and all strictly intermediate vertices
`i + (t : Fin (2 * k + 1))` (`1 ≤ t < m`) are red (`2 ≤ m ≤ 2 * k + 1`), then `m` is even, derived
from `even_of_isRed_interval` via `E.reverse`. -/
theorem even_of_isBlue_interval {k : ℕ} (hk : 1 ≤ k)
    {M : SimpleGraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hle : mycielski (SimpleGraph.cycleGraph (2 * k + 1)) ≤ M)
    (hno_self : ∀ i : Fin (2 * k + 1), ¬ M.Adj (.inl i) (.inr (.inl i)))
    {E : Digraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hEM : E.IsOrientationOf M) (hEst : IsSemiTransitiveDigraph E)
    (hdich : ∀ j : Fin (2 * k + 1), IsRed E j ∨ IsBlue E j)
    (hp1 : ∀ b r : Fin (2 * k + 1),
      (SimpleGraph.cycleGraph (2 * k + 1)).Adj b r →
      IsBlue E b → IsRed E r → E.Adj (.inl b) (.inl r))
    {i : Fin (2 * k + 1)} {m : ℕ} (hm2 : 2 ≤ m) (hm_le : m ≤ 2 * k + 1)
    (hstart : IsBlue E i) (hend : IsBlue E (i + (m : Fin (2 * k + 1))))
    (hmid : ∀ t : ℕ, 1 ≤ t → t < m → IsRed E (i + (t : Fin (2 * k + 1)))) :
    Even m := by
  have hdich_rev : ∀ j : Fin (2 * k + 1), IsRed E.reverse j ∨ IsBlue E.reverse j := by
    intro j
    simpa [or_comm] using hdich j
  have hp1_rev : ∀ b r : Fin (2 * k + 1),
      (SimpleGraph.cycleGraph (2 * k + 1)).Adj b r →
      IsBlue E.reverse b → IsRed E.reverse r → E.reverse.Adj (.inl b) (.inl r) := by
    intro b r hbr hb hr
    rw [isBlue_reverse_iff] at hb
    rw [isRed_reverse_iff] at hr
    exact hp1 r b hbr.symm hr hb
  exact even_of_isRed_interval hk hle hno_self
    (Digraph.isOrientationOf_reverse_iff.mpr hEM) hEst.reverse hdich_rev hp1_rev
    hm2 hm_le (isRed_reverse_iff E i |>.mpr hstart)
    (isRed_reverse_iff E (i + (m : Fin (2 * k + 1))) |>.mpr hend)
    (fun t ht1 htm ↦ isBlue_reverse_iff E (i + (t : Fin (2 * k + 1))) |>.mpr (hmid t ht1 htm))

end Properties

section MainTheorems

private lemma exists_adj_adj_or_reverse_of_cycleGraph_odd {k : ℕ} (hk : 1 ≤ k)
    {M : SimpleGraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hle : mycielski (SimpleGraph.cycleGraph (2 * k + 1)) ≤ M)
    {D : Digraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hDM : D.IsOrientationOf M) :
    ∃ i : Fin (2 * k + 1),
      (D.Adj (.inl i) (.inl (i + 1)) ∧ D.Adj (.inl (i + 1)) (.inl (i + 2))) ∨
      (D.Adj (.inl (i + 2)) (.inl (i + 1)) ∧ D.Adj (.inl (i + 1)) (.inl i)) := by
  by_contra hno
  push Not at hno
  classical
  let dir : ℕ → Bool := fun t ↦
    decide (D.Adj (.inl (t : Fin (2 * k + 1))) (.inl ((t + 1 : ℕ) : Fin (2 * k + 1))))
  have hflip : ∀ t : ℕ, dir (t + 1) = !dir t := by
    intro t
    let i : Fin (2 * k + 1) := (t : Fin (2 * k + 1))
    have hi1 : ((t + 1 : ℕ) : Fin (2 * k + 1)) = i + 1 := by
      dsimp only [i]
      rw [Nat.cast_add, Nat.cast_one]
    have hi2 : ((t + 2 : ℕ) : Fin (2 * k + 1)) = i + 2 := by
      dsimp only [i]
      rw [Nat.cast_add]
      norm_num
    have hM1 : M.Adj (.inl i) (.inl (i + 1)) :=
      hle ((mycielski_adj_inl_inl _ i (i + 1)).mpr (cycleGraph_adj_add_one hk i))
    have hM2 : M.Adj (.inl (i + 1)) (.inl (i + 2)) :=
      hle ((mycielski_adj_inl_inl _ (i + 1) (i + 2)).mpr (cycleGraph_adj_add_one_add_one hk i))
    have hno_i := hno i
    dsimp only [dir]
    rw [show (t : Fin (2 * k + 1)) = i from rfl, hi1, hi2]
    by_cases h01 : D.Adj (.inl i) (.inl (i + 1)) <;>
      by_cases h12 : D.Adj (.inl (i + 1)) (.inl (i + 2))
    · exact (hno_i.1 h01 h12).elim
    · simp [h01, h12]
    · simp [h01, h12]
    · have h10 := (hDM.adj_or_adj_of_adj hM1).resolve_left h01
      have h21 := (hDM.adj_or_adj_of_adj hM2).resolve_left h12
      exact (hno_i.2 h21 h10).elim
  have hstep2 : ∀ t : ℕ, dir (t + 2) = dir t := by
    intro t
    rw [hflip (t + 1), hflip t, Bool.not_not]
  have heven : ∀ n : ℕ, dir (2 * n) = dir 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simpa [Nat.mul_add] using (hstep2 (2 * n)).trans ih
  have hodd : dir (2 * k + 1) = !dir 0 := by
    rw [hflip (2 * k), heven k]
  have hwrap : dir (2 * k + 1) = dir 0 := by
    dsimp only [dir]
    have h0 : ((2 * k + 1 : ℕ) : Fin (2 * k + 1)) = ((0 : ℕ) : Fin (2 * k + 1)) := by simp
    have h1 : ((2 * k + 1 + 1 : ℕ) : Fin (2 * k + 1)) = ((0 + 1 : ℕ) : Fin (2 * k + 1)) := by
      rw [Nat.cast_add (2 * k + 1) 1, h0, ← Nat.cast_add]
    rw [h0, h1]
  rw [hwrap] at hodd
  cases h0 : dir 0 <;> simp [h0] at hodd

private lemma exists_isRed_and_isBlue_of_isSource {k : ℕ} (hk : 1 ≤ k)
    {M : SimpleGraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hle : mycielski (SimpleGraph.cycleGraph (2 * k + 1)) ≤ M)
    (hno_self : ∀ i : Fin (2 * k + 1), ¬ M.Adj (.inl i) (.inr (.inl i)))
    {D : Digraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hDM : D.IsOrientationOf M) (hDst : IsSemiTransitiveDigraph D)
    (hdich : ∀ j : Fin (2 * k + 1), IsRed D j ∨ IsBlue D j) :
    (∃ r : Fin (2 * k + 1), IsRed D r) ∧ (∃ b : Fin (2 * k + 1), IsBlue D b) := by
  obtain ⟨i, hfwd | hbwd⟩ := exists_adj_adj_or_reverse_of_cycleGraph_odd hk hle hDM
  · obtain ⟨hb, hr⟩ := isBlue_and_isRed_of_adj_adj hk hle hno_self hDM hDst hdich
      hfwd.1 hfwd.2
    exact ⟨⟨i + 2, hr⟩, ⟨i, hb⟩⟩
  · obtain ⟨hb, hr⟩ := isBlue_and_isRed_of_adj_adj_reverse hk hle hno_self hDM hDst hdich
      hbwd.1 hbwd.2
    exact ⟨⟨i, hr⟩, ⟨i + 2, hb⟩⟩

private lemma exists_isRed_and_isBlue_succ {k : ℕ}
    {D : Digraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hDo : D.IsOriented)
    (hdich : ∀ j : Fin (2 * k + 1), IsRed D j ∨ IsBlue D j)
    (hred : ∃ r : Fin (2 * k + 1), IsRed D r)
    (hblue : ∃ b : Fin (2 * k + 1), IsBlue D b) :
    ∃ s : Fin (2 * k + 1), IsRed D s ∧ IsBlue D (s + 1) := by
  by_contra hno
  push Not at hno
  have hprop : ∀ x : Fin (2 * k + 1), IsRed D x → IsRed D (x + 1) :=
    fun x hx ↦ (hdich (x + 1)).resolve_right (hno x hx)
  obtain ⟨r, hr⟩ := hred
  obtain ⟨b, hb⟩ := hblue
  have hall : ∀ t : ℕ, IsRed D (r + (t : Fin (2 * k + 1))) := by
    intro t
    induction t with
    | zero => simpa using hr
    | succ t ih =>
      rw [← fin_add_nat_add_one]
      exact hprop _ ih
  have hr_b : IsRed D b := by
    have heq : r + ((b - r).val : Fin (2 * k + 1)) = b := by
      rw [Fin.cast_val_eq_self, add_sub_cancel]
    exact heq ▸ hall (b - r).val
  exact not_isRed_and_isBlue hDo b ⟨hr_b, hb⟩

/-- Any graph `M` on `Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit` (`k ≥ 1`) containing
`mycielski (SimpleGraph.cycleGraph (2 * k + 1))` as a spanning subgraph, with no apex-to-original
edges and no matching original-to-shadow edges `(.inl i, .inr (.inl i))`, is not semi-transitive.
-/
theorem not_isSemiTransitive_of_mycielski_cycleGraph_odd_le {k : ℕ} (hk : 1 ≤ k)
    {M : SimpleGraph (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hle : mycielski (SimpleGraph.cycleGraph (2 * k + 1)) ≤ M)
    (hno_x : ∀ i : Fin (2 * k + 1), ¬ M.Adj (.inr (.inr ())) (.inl i))
    (hno_self : ∀ i : Fin (2 * k + 1), ¬ M.Adj (.inl i) (.inr (.inl i))) :
    ¬ IsSemiTransitive M := by
  intro hM
  obtain ⟨D, hDM, hDst, hsrc⟩ := hM.exists_isSource (.inr (.inr ()))
  have hdich : ∀ j : Fin (2 * k + 1), IsRed D j ∨ IsBlue D j :=
    isRed_or_isBlue_of_isSource hk hle hno_x hDM hDst hsrc
  have hp1 : ∀ b r : Fin (2 * k + 1),
      (SimpleGraph.cycleGraph (2 * k + 1)).Adj b r →
      IsBlue D b → IsRed D r → D.Adj (.inl b) (.inl r) :=
    fun b r hbr hb hr ↦ adj_of_isBlue_of_isRed hle hno_x hDM hDst hsrc hbr hb hr
  obtain ⟨hred, hblue⟩ := exists_isRed_and_isBlue_of_isSource hk hle hno_self hDM hDst hdich
  obtain ⟨s, hs_red, hs1_blue⟩ :=
    exists_isRed_and_isBlue_succ hDst.isOriented hdich hred hblue
  classical
  let f : ℕ → Bool := fun t ↦ decide (IsRed D (s + (t : Fin (2 * k + 1))))
  have hf_true : ∀ t : ℕ, f t = true ↔ IsRed D (s + (t : Fin (2 * k + 1))) := by
    intro t
    simp [f]
  have hf_false : ∀ t : ℕ, f t = false ↔ IsBlue D (s + (t : Fin (2 * k + 1))) := by
    intro t
    simp only [f, decide_eq_false_iff_not]
    exact ⟨fun hn ↦ (hdich _).resolve_left hn,
      fun hb hr ↦ not_isRed_and_isBlue hDst.isOriented _ ⟨hr, hb⟩⟩
  have hf0 : f 0 = true := (hf_true 0).mpr (by simpa using hs_red)
  have hf1 : f 1 = false := (hf_false 1).mpr (by simpa using hs1_blue)
  have hf_per : f (2 * k + 1) = true :=
    (hf_true (2 * k + 1)).mpr (by rw [add_two_mul_add_one]; exact hs_red)
  have hf_per1 : f (2 * k + 2) = false :=
    (hf_false (2 * k + 2)).mpr (by rw [add_two_mul_add_two]; exact hs1_blue)
  have hparity : ∀ t : ℕ, 1 ≤ t → t ≤ 2 * k + 1 → f (t - 1) ≠ f t →
      (f t = true ↔ Even t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht1 htm hcross
      rcases eq_or_lt_of_le ht1 with rfl | ht2
      · simp [hf1]
      · cases hft : f t with
        | true =>
          let S : Finset ℕ := (Finset.range t).filter (fun a ↦ f a = true)
          have hS : S.Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hf0⟩⟩
          let a : ℕ := S.max' hS
          have ha_mem := Finset.mem_filter.mp (S.max'_mem hS)
          have ha_lt : a < t := Finset.mem_range.mp ha_mem.1
          have hfa : f a = true := ha_mem.2
          have hft1 : f (t - 1) = false := by
            cases h : f (t - 1) <;> simp_all
          have ha_ne : a ≠ t - 1 := by
            intro heq
            rw [heq, hft1] at hfa
            exact Bool.false_ne_true hfa
          have ha1_lt : a + 1 < t := by omega
          have hmid_f : ∀ u : ℕ, a < u → u < t → f u = false := by
            intro u hau hut
            by_contra hne
            have hu_true : f u = true := by cases h : f u <;> simp_all
            have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hut, hu_true⟩
            have hle_a := S.le_max' u huS
            omega
          have hfa1 : f (a + 1) = false := hmid_f (a + 1) (by omega) ha1_lt
          have he_a : Even a := by
            rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
            · rw [ha0]
              exact ⟨0, rfl⟩
            · have ih_a1 := ih (a + 1) ha1_lt (by omega) (by omega)
                (by simp [hfa, hfa1])
              rw [hfa1] at ih_a1
              have ho_a1 : Odd (a + 1) :=
                Nat.not_even_iff_odd.mp (fun he ↦ Bool.false_ne_true (ih_a1.mpr he))
              rw [Nat.odd_add_one, Nat.not_odd_iff_even] at ho_a1
              exact ho_a1
          have he_diff : Even (t - a) := by
            refine even_of_isRed_interval hk hle hno_self hDM hDst hdich hp1
              (i := s + (a : Fin (2 * k + 1))) (m := t - a) (by omega) (by omega)
              ((hf_true a).mp hfa) ?_ ?_
            · rw [fin_add_nat_add, Nat.add_sub_of_le ha_lt.le]
              exact (hf_true t).mp hft
            · intro r hr1 hrm
              rw [fin_add_nat_add]
              exact (hf_false (a + r)).mp (hmid_f (a + r) (by omega) (by omega))
          have he_t : Even t := (Nat.even_sub ha_lt.le).mp he_diff |>.mpr he_a
          simp [he_t]
        | false =>
          let S : Finset ℕ := (Finset.range t).filter (fun a ↦ f a = false)
          have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, hf1⟩
          let a : ℕ := S.max' ⟨1, h1S⟩
          have ha_mem := Finset.mem_filter.mp (S.max'_mem ⟨1, h1S⟩)
          have ha_ge : 1 ≤ a := S.le_max' 1 h1S
          have ha_lt : a < t := Finset.mem_range.mp ha_mem.1
          have hfa : f a = false := ha_mem.2
          have hft1 : f (t - 1) = true := by
            cases h : f (t - 1) <;> simp_all
          have ha_ne : a ≠ t - 1 := by
            intro heq
            rw [heq, hft1] at hfa
            exact Bool.false_ne_true.symm hfa
          have ha1_lt : a + 1 < t := by omega
          have hmid_f : ∀ u : ℕ, a < u → u < t → f u = true := by
            intro u hau hut
            by_contra hne
            have hu_false : f u = false := by cases h : f u <;> simp_all
            have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hut, hu_false⟩
            have hle_a := S.le_max' u huS
            omega
          have hfa1 : f (a + 1) = true := hmid_f (a + 1) (by omega) ha1_lt
          have ho_a : Odd a := by
            have ih_a1 := ih (a + 1) ha1_lt (by omega) (by omega)
              (by simp [hfa, hfa1])
            have he_a1 : Even (a + 1) := ih_a1.mp hfa1
            rw [Nat.even_add_one, Nat.not_even_iff_odd] at he_a1
            exact he_a1
          have he_diff : Even (t - a) := by
            refine even_of_isBlue_interval hk hle hno_self hDM hDst hdich hp1
              (i := s + (a : Fin (2 * k + 1))) (m := t - a) (by omega) (by omega)
              ((hf_false a).mp hfa) ?_ ?_
            · rw [fin_add_nat_add, Nat.add_sub_of_le ha_lt.le]
              exact (hf_false t).mp hft
            · intro r hr1 hrm
              rw [fin_add_nat_add]
              exact (hf_true (a + r)).mp (hmid_f (a + r) (by omega) (by omega))
          have ho_t : ¬ Even t := by
            intro he_t
            have he_a := (Nat.even_sub ha_lt.le).mp he_diff |>.mp he_t
            exact Nat.not_even_iff_odd.mpr ho_a he_a
          simp [ho_t]
  let Q : Finset ℕ := (Finset.range (2 * k + 1)).filter (fun q ↦ f q = false)
  have h1Q : 1 ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (one_lt_odd hk), hf1⟩
  let q : ℕ := Q.max' ⟨1, h1Q⟩
  have hq_mem := Finset.mem_filter.mp (Q.max'_mem ⟨1, h1Q⟩)
  have hq_ge : 1 ≤ q := Q.le_max' 1 h1Q
  have hq_lt : q < 2 * k + 1 := Finset.mem_range.mp hq_mem.1
  have hfq : f q = false := hq_mem.2
  have hmid_q : ∀ u : ℕ, q < u → u ≤ 2 * k + 1 → f u = true := by
    intro u hqu hu_le
    rcases eq_or_lt_of_le hu_le with rfl | hu_lt
    · exact hf_per
    · by_contra hne
      have hu_false : f u = false := by cases h : f u <;> simp_all
      have huQ : u ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, hu_false⟩
      have hle_q := Q.le_max' u huQ
      omega
  have hfq1 : f (q + 1) = true := hmid_q (q + 1) (by omega) (by omega)
  have he_q1 : Even (q + 1) :=
    (hparity (q + 1) (by omega) (by omega) (by simp [hfq, hfq1])).mp hfq1
  have he_diff : Even (2 * k + 2 - q) := by
    refine even_of_isBlue_interval hk hle hno_self hDM hDst hdich hp1
      (i := s + (q : Fin (2 * k + 1))) (m := 2 * k + 2 - q) (by omega) (by omega)
      ((hf_false q).mp hfq) ?_ ?_
    · rw [fin_add_nat_add, Nat.add_sub_of_le (by omega)]
      exact (hf_false (2 * k + 2)).mp hf_per1
    · intro r hr1 hrm
      rw [fin_add_nat_add]
      exact (hf_true (q + r)).mp (hmid_q (q + r) (by omega) (by omega))
  have he_2k2 : Even (2 * k + 2) := ⟨k + 1, by ring⟩
  have he_q : Even q := (Nat.even_sub (by omega : q ≤ 2 * k + 2)).mp he_diff |>.mp he_2k2
  rw [Nat.even_add_one] at he_q1
  exact he_q1 he_q

/-- For every `k ≥ 1`, the Mycielski graph `μ(C_{2k+1})` is not semi-transitive. -/
theorem not_isSemiTransitive_mycielski_cycleGraph_odd (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsSemiTransitive (mycielski (SimpleGraph.cycleGraph (2 * k + 1))) :=
  not_isSemiTransitive_of_mycielski_cycleGraph_odd_le hk le_rfl
    (fun i ↦ mycielski_adj_inr_inr_inl (SimpleGraph.cycleGraph (2 * k + 1)) i)
    (fun i ↦ by
      rw [mycielski_adj_inl_inr_inl]
      exact (SimpleGraph.cycleGraph (2 * k + 1)).loopless.irrefl i)

/-- For every `k ≥ 1`, Hameed's extended Mycielski graph `μ'(C_{2k+1})` is not semi-transitive,
proved by the same argument as `not_isSemiTransitive_mycielski_cycleGraph_odd`. -/
theorem not_isSemiTransitive_extMycielski_cycleGraph_odd (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsSemiTransitive (extMycielski (SimpleGraph.cycleGraph (2 * k + 1))) :=
  not_isSemiTransitive_of_mycielski_cycleGraph_odd_le hk
    (mycielski_le_extMycielski (SimpleGraph.cycleGraph (2 * k + 1)))
    (fun i ↦ extMycielski_adj_inr_inr_inl (SimpleGraph.cycleGraph (2 * k + 1)) i)
    (fun i ↦ by
      rw [extMycielski_adj_inl_inr_inl]
      exact fun h ↦ h rfl)

end MainTheorems

end Papers.arxiv_2408_05066
