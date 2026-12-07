module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Shamsazad, "Quantum Resistant
   Ciphertext-Policy Attribute-Based Encryption Scheme with Flexible Access Structure",
   arXiv:2401.14076, https://arxiv.org/abs/2401.14076. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2401_14076.NativeInv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Certificate for `invModPList`

Proves `computableInPolyTime_invModPList`, certifying that `invModPList p n a` (Extended
Euclidean Algorithm inversion in `ℤ_p[X] / (X^n + 1)`) runs in uniform deterministic
polynomial time (`ComputableInPolyTime`) with binary modulus `p`, unary degree `n`, and framed
binary coefficient list `a`.
-/

public section

namespace Papers.arxiv_2401_14076

open Turing.MultiTapeTM

private lemma length_encList_nat_le (l : List ℕ) (p k : ℕ)
    (hlen : l.length ≤ k) (hle : ∀ x ∈ l, x ≤ p) :
    (encList encNat l).length ≤ k * (2 * (encNat p).length + 1) := by
  have h1 : ∀ a ∈ l, (encNat a).length ≤ (encNat p).length := by
    intro a ha
    simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.size_le_size (hle a ha)
  exact (length_encList_le encNat l h1).trans (Nat.mul_le_mul_right _ hlen)

private lemma polyBounded_encList_bound {α : Type} {encIn : α ↪ List Bool}
    {pFn nFn : α → ℕ} (hp : ComputableInPolyTime pFn encIn encNat)
    (hn : ComputableInPolyTime nFn encIn encUnary) :
    PolyBounded (fun x => (encIn x).length)
      (fun x => (nFn x + 1) * (2 * (encNat (pFn x)).length + 1)) := by
  have hn1 : PolyBounded (fun x => (encIn x).length) (fun x => nFn x + 1) :=
    hn.polyBounded.add (.const 1)
  have hp1 : PolyBounded (fun x => (encIn x).length)
      (fun x => 2 * (encNat (pFn x)).length + 1) :=
    ((PolyBounded.const 2).mul hp.polyBounded_length).add (.const 1)
  exact hn1.mul hp1

private theorem trimZeros_step_eq (l : List ℕ) :
    l.reverse.foldl (fun acc x => if acc.isEmpty && x == 0 then [] else x :: acc) [] =
      (l.reverse.dropWhile (· == 0)).reverse := by
  suffices h : ∀ m : List ℕ,
      m.foldl (fun acc x => if acc.isEmpty && x == 0 then [] else x :: acc) [] =
        (m.dropWhile (· == 0)).reverse from h l.reverse
  intro m
  induction m with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x == 0
    · simp only [List.foldl_cons, List.isEmpty_nil, hx, Bool.and_self, ite_true,
        List.dropWhile_cons, ih]
    · simp only [List.foldl_cons, List.isEmpty_nil, hx, Bool.and_false, Bool.false_eq_true,
        ite_false, List.dropWhile_cons]
      have hfold : ∀ (acc ys : List ℕ), acc ≠ [] →
          ys.foldl (fun acc y => if acc.isEmpty && y == 0 then [] else y :: acc) acc =
            ys.reverse ++ acc := by
        intro acc ys hne
        induction ys generalizing acc with
        | nil => simp
        | cons y ys' ihy =>
          have hemp : acc.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
          simp only [List.foldl_cons, hemp, Bool.false_and, Bool.false_eq_true, ite_false]
          rw [ihy (y :: acc) (by simp), List.reverse_cons, List.append_assoc,
            List.singleton_append]
      rw [hfold [x] xs (by simp), List.reverse_cons]

private theorem trimZeros_length_le (l : List ℕ) : (trimZeros l).length ≤ l.length := by
  rw [trimZeros_eq, trimZeros_step_eq, List.length_reverse]
  exact (List.IsSuffix.length_le (List.dropWhile_suffix _)).trans (by simp)

private theorem computableInPolyTime_trimZeros :
    ComputableInPolyTime trimZeros (encList encNat) (encList encNat) := by
  have hlist : ComputableInPolyTime (List.reverse (α := ℕ)) (encList encNat) (encList encNat) :=
    ComputableInPolyTime.listReverse encNat
  have hinit : ComputableInPolyTime (fun _ : List ℕ => ([] : List ℕ))
      (encList encNat) (encList encNat) := by
    polytime
  have hstep : ComputableInPolyTime
      (fun s : List ℕ × ℕ => if s.1.isEmpty && s.2 == 0 then ([] : List ℕ) else s.2 :: s.1)
      (encPair (encList encNat) encNat) (encList encNat) := by
    have hcond : ComputableInPolyTime (fun s : List ℕ × ℕ => s.1.isEmpty && s.2 == 0)
        (encPair (encList encNat) encNat) encBool := by
      have h1 : ComputableInPolyTime (fun s : List ℕ × ℕ => s.1.isEmpty)
          (encPair (encList encNat) encNat) encBool :=
        (ComputableInPolyTime.listIsEmpty' encNat).comp
          (ComputableInPolyTime.fst (encList encNat) encNat)
      have h2 : ComputableInPolyTime (fun s : List ℕ × ℕ => s.2 == 0)
          (encPair (encList encNat) encNat) encBool := by
        polytime
      exact ComputableInPolyTime.bool_and' h1 h2
    have hthen : ComputableInPolyTime (fun _ : List ℕ × ℕ => ([] : List ℕ))
        (encPair (encList encNat) encNat) (encList encNat) := by
      polytime
    have helse : ComputableInPolyTime (fun s : List ℕ × ℕ => s.2 :: s.1)
        (encPair (encList encNat) encNat) (encList encNat) := by
      polytime
    exact ComputableInPolyTime.ite hcond hthen helse
  have hspec := ComputableInPolyTime.foldl_spec
    (step := fun acc x => if acc.isEmpty && x == 0 then ([] : List ℕ) else x :: acc)
    hlist hinit hstep
    (fun _ consumed state => state.Sublist consumed.reverse)
    (fun _ => List.Sublist.refl _)
    (fun x consumed state value _ hsub => by
      split_ifs
      · exact List.nil_sublist _
      · simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
        exact List.Sublist.cons_cons value hsub)
    (PolyBounded.self (size := fun l : List ℕ => (encList encNat l).length))
    (fun x consumed state hpref hsub => by
      rcases hpref with ⟨rest, hrest⟩
      have hrev : x = rest.reverse ++ consumed.reverse := by
        have := (congrArg List.reverse hrest).symm
        simpa using this
      have hsub_x : state.Sublist x := hsub.trans (by rw [hrev]; simp)
      exact length_encList_sublist encNat hsub_x)
  have heq :
      (fun x : List ℕ =>
        x.reverse.foldl (fun acc y => if acc.isEmpty && y == 0 then [] else y :: acc) []) =
      trimZeros := by
    funext l; rfl
  exact heq ▸ hspec.1

private theorem computableInPolyTime_trimZeros' {α : Type} {encIn : α ↪ List Bool}
    {f : α → List ℕ} (hf : ComputableInPolyTime f encIn (encList encNat)) :
    ComputableInPolyTime (fun x => trimZeros (f x)) encIn (encList encNat) :=
  computableInPolyTime_trimZeros.comp' hf

private theorem computableInPolyTime_polyNormalize :
    ComputableInPolyTime (fun x : ℕ × List ℕ => polyNormalize x.1 x.2)
      (encPair encNat (encList encNat)) (encList encNat) := by
  have hmap : ComputableInPolyTime (fun x : ℕ × List ℕ => x.2.map (· % x.1))
      (encPair encNat (encList encNat)) (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd encNat (encList encNat)) ?_
    exact ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.snd (encPair encNat (encList encNat)) encNat)
      ((ComputableInPolyTime.fst encNat (encList encNat)).comp
        (ComputableInPolyTime.fst (encPair encNat (encList encNat)) encNat))
  exact computableInPolyTime_trimZeros' hmap

private theorem computableInPolyTime_polyNormalize' {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {f : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hf : ComputableInPolyTime f encIn (encList encNat)) :
    ComputableInPolyTime (fun x => polyNormalize (p x) (f x)) encIn (encList encNat) := by
  have heq :
      (fun x => (fun y : ℕ × List ℕ => polyNormalize y.1 y.2) (p x, f x)) =
      (fun x => polyNormalize (p x) (f x)) := by
    funext x; dsimp only
  exact heq ▸ computableInPolyTime_polyNormalize.comp' (hp.prod hf)

private theorem computableInPolyTime_polyAddMod :
    ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => polyAddMod x.1 x.2.1 x.2.2)
      (encPair encNat (encPair (encList encNat) (encList encNat))) (encList encNat) := by
  refine computableInPolyTime_trimZeros' ?_
  have hlen : ComputableInPolyTime
      (fun x : ℕ × List ℕ × List ℕ => max x.2.1.length x.2.2.length)
      (encPair encNat (encPair (encList encNat) (encList encNat))) encUnary := by
    polytime
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlen) ?_
  have hsum : ComputableInPolyTime
      (fun y : (ℕ × List ℕ × List ℕ) × ℕ => y.1.2.1.getD y.2 0 + y.1.2.2.getD y.2 0)
      (encPair (encPair encNat (encPair (encList encNat) (encList encNat))) encUnary) encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.listGetDWithInput (by polytime)
        (ComputableInPolyTime.snd _ encUnary) 0)
      (ComputableInPolyTime.listGetDWithInput (by polytime)
        (ComputableInPolyTime.snd _ encUnary) 0)
  exact ComputableInPolyTime.binary_mod' hsum (by polytime)

private theorem computableInPolyTime_polyAddMod' {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {a b : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (ha : ComputableInPolyTime a encIn (encList encNat))
    (hb : ComputableInPolyTime b encIn (encList encNat)) :
    ComputableInPolyTime (fun x => polyAddMod (p x) (a x) (b x)) encIn (encList encNat) := by
  have heq :
      (fun x => (fun y : ℕ × List ℕ × List ℕ => polyAddMod y.1 y.2.1 y.2.2) (p x, (a x, b x))) =
      (fun x => polyAddMod (p x) (a x) (b x)) := by
    funext x; dsimp only
  exact heq ▸ computableInPolyTime_polyAddMod.comp' (hp.prod (ha.prod hb))

private theorem computableInPolyTime_polySubMod :
    ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => polySubMod x.1 x.2.1 x.2.2)
      (encPair encNat (encPair (encList encNat) (encList encNat))) (encList encNat) := by
  refine computableInPolyTime_trimZeros' ?_
  have hlen : ComputableInPolyTime
      (fun x : ℕ × List ℕ × List ℕ => max x.2.1.length x.2.2.length)
      (encPair encNat (encPair (encList encNat) (encList encNat))) encUnary := by
    polytime
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlen) ?_
  have hp : ComputableInPolyTime
      (fun y : (ℕ × List ℕ × List ℕ) × ℕ => y.1.1)
      (encPair (encPair encNat (encPair (encList encNat) (encList encNat))) encUnary) encNat := by
    polytime
  have ha : ComputableInPolyTime
      (fun y : (ℕ × List ℕ × List ℕ) × ℕ => y.1.2.1.getD y.2 0 % y.1.1)
      (encPair (encPair encNat (encPair (encList encNat) (encList encNat))) encUnary) encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.listGetDWithInput (by polytime)
        (ComputableInPolyTime.snd _ encUnary) 0) hp
  have hb : ComputableInPolyTime
      (fun y : (ℕ × List ℕ × List ℕ) × ℕ => y.1.2.2.getD y.2 0 % y.1.1)
      (encPair (encPair encNat (encPair (encList encNat) (encList encNat))) encUnary) encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.listGetDWithInput (by polytime)
        (ComputableInPolyTime.snd _ encUnary) 0) hp
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub' (ComputableInPolyTime.binary_add' ha hp) hb) hp

private theorem computableInPolyTime_polySubMod' {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {a b : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (ha : ComputableInPolyTime a encIn (encList encNat))
    (hb : ComputableInPolyTime b encIn (encList encNat)) :
    ComputableInPolyTime (fun x => polySubMod (p x) (a x) (b x)) encIn (encList encNat) := by
  have heq :
      (fun x => (fun y : ℕ × List ℕ × List ℕ => polySubMod y.1 y.2.1 y.2.2) (p x, (a x, b x))) =
      (fun x => polySubMod (p x) (a x) (b x)) := by
    funext x; dsimp only
  exact heq ▸ computableInPolyTime_polySubMod.comp' (hp.prod (ha.prod hb))

private theorem computableInPolyTime_polyScaleMod :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × List ℕ => polyScaleMod x.1.1 x.1.2 x.2)
      (encPair (encPair encNat encNat) (encList encNat)) (encList encNat) := by
  refine computableInPolyTime_trimZeros' ?_
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.snd (encPair encNat encNat) (encList encNat)) ?_
  have hc : ComputableInPolyTime (fun z : ((ℕ × ℕ) × List ℕ) × ℕ => z.1.1.2)
      (encPair (encPair (encPair encNat encNat) (encList encNat)) encNat) encNat := by
    polytime
  have hp : ComputableInPolyTime (fun z : ((ℕ × ℕ) × List ℕ) × ℕ => z.1.1.1)
      (encPair (encPair (encPair encNat encNat) (encList encNat)) encNat) encNat := by
    polytime
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' hc (ComputableInPolyTime.snd _ encNat)) hp

private theorem computableInPolyTime_polyScaleMod' {α : Type} {encIn : α ↪ List Bool}
    {p c : α → ℕ} {a : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat)
    (ha : ComputableInPolyTime a encIn (encList encNat)) :
    ComputableInPolyTime (fun x => polyScaleMod (p x) (c x) (a x)) encIn (encList encNat) := by
  have heq :
      (fun x => (fun y : (ℕ × ℕ) × List ℕ => polyScaleMod y.1.1 y.1.2 y.2) ((p x, c x), a x)) =
      (fun x => polyScaleMod (p x) (c x) (a x)) := by
    funext x; dsimp only
  exact heq ▸ computableInPolyTime_polyScaleMod.comp' ((hp.prod hc).prod ha)

private theorem computableInPolyTime_polyMulMod :
    ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => polyMulMod x.1 x.2.1 x.2.2)
      (encPair encNat (encPair (encList encNat) (encList encNat))) (encList encNat) := by
  refine computableInPolyTime_trimZeros' ?_
  have hlen : ComputableInPolyTime
      (fun x : ℕ × List ℕ × List ℕ => x.2.1.length + x.2.2.length)
      (encPair encNat (encPair (encList encNat) (encList encNat))) encUnary := by
    polytime
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlen) ?_
  have hinner : ComputableInPolyTime
      (fun y : (ℕ × List ℕ × List ℕ) × ℕ =>
        (List.range (y.2 + 1)).map fun i => y.1.2.1.getD i 0 * y.1.2.2.getD (y.2 - i) 0)
      (encPair (encPair encNat (encPair (encList encNat) (encList encNat))) encUnary)
      (encList encNat) := by
    have hrk : ComputableInPolyTime
        (fun y : (ℕ × List ℕ × List ℕ) × ℕ => List.range (y.2 + 1))
        (encPair (encPair encNat (encPair (encList encNat) (encList encNat))) encUnary)
        (encList encUnary) := by
      polytime
    refine ComputableInPolyTime.mapWithInput hrk ?_
    have ha : ComputableInPolyTime
        (fun z : ((ℕ × List ℕ × List ℕ) × ℕ) × ℕ => z.1.1.2.1.getD z.2 0)
        (encPair (encPair (encPair encNat (encPair (encList encNat) (encList encNat))) encUnary)
          encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (by polytime)
        (ComputableInPolyTime.snd _ encUnary) 0
    have hidx : ComputableInPolyTime
        (fun z : ((ℕ × List ℕ × List ℕ) × ℕ) × ℕ => z.1.2 - z.2)
        (encPair (encPair (encPair encNat (encPair (encList encNat) (encList encNat))) encUnary)
          encUnary) encUnary := by
      polytime
    have hb : ComputableInPolyTime
        (fun z : ((ℕ × List ℕ × List ℕ) × ℕ) × ℕ => z.1.1.2.2.getD (z.1.2 - z.2) 0)
        (encPair (encPair (encPair encNat (encPair (encList encNat) (encList encNat))) encUnary)
          encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (by polytime) hidx 0
    exact ComputableInPolyTime.binary_mul' ha hb
  exact ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_sum.comp hinner)
    (by polytime)

private theorem computableInPolyTime_polyMulMod' {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {a b : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (ha : ComputableInPolyTime a encIn (encList encNat))
    (hb : ComputableInPolyTime b encIn (encList encNat)) :
    ComputableInPolyTime (fun x => polyMulMod (p x) (a x) (b x)) encIn (encList encNat) := by
  have heq :
      (fun x => (fun y : ℕ × List ℕ × List ℕ => polyMulMod y.1 y.2.1 y.2.2) (p x, (a x, b x))) =
      (fun x => polyMulMod (p x) (a x) (b x)) := by
    funext x; dsimp only
  exact heq ▸ computableInPolyTime_polyMulMod.comp' (hp.prod (ha.prod hb))

private theorem computableInPolyTime_padCoeffs :
    ComputableInPolyTime (fun x : ℕ × List ℕ => padCoeffs x.1 x.2)
      (encPair encUnary (encList encNat)) (encList encNat) := by
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary (encList encNat))) ?_
  exact ComputableInPolyTime.listGetDWithInput (by polytime)
    (ComputableInPolyTime.snd _ encUnary) 0

private theorem computableInPolyTime_cyclotomicList :
    ComputableInPolyTime cyclotomicList encUnary (encList encNat) := by
  have hcond : ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encUnary encBool := by
    polytime
  have hthen : ComputableInPolyTime (fun _ : ℕ => ([] : List ℕ)) encUnary (encList encNat) := by
    polytime
  have helse : ComputableInPolyTime
      (fun n : ℕ => 1 :: List.replicate (n - 1) 0 ++ [1]) encUnary (encList encNat) := by
    polytime
  have heq :
      (fun n : ℕ =>
        if decide (n = 0) then ([] : List ℕ) else 1 :: List.replicate (n - 1) 0 ++ [1]) =
      cyclotomicList := by
    funext n; simp only [cyclotomicList_eq, decide_eq_true_eq]
  exact heq ▸ ComputableInPolyTime.ite hcond hthen helse

private theorem computableInPolyTime_polyDivStep :
    ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) =>
        polyDivStep x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat)))
      (encPair (encList encNat) (encList encNat)) := by
  have hp : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) => x.1.1.1)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) encNat := by
    polytime
  have hn : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) => x.1.1.2)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) encUnary := by
    polytime
  have hb : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) => x.1.2.1)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) (encList encNat) := by
    polytime
  have hinvLc : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) => x.1.2.2)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) encNat := by
    polytime
  have hq : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) => x.2.1)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) (encList encNat) := by
    polytime
  have hr2in : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) => x.2.2)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) (encList encNat) := by
    polytime
  have hr : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) => trimZeros x.2.2)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) (encList encNat) :=
    computableInPolyTime_trimZeros' hr2in
  have hcond1 : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) => decide (x.1.1.1 ≤ 1))
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) encBool :=
    ComputableInPolyTime.binary_le' hp (ComputableInPolyTime.const 1)
  have hcond2 : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) => x.1.2.1.isEmpty)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp hb
  have hr_len : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) => (trimZeros x.2.2).length)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hr
  have hb_len : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) => x.1.2.1.length)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hb
  have hcond3 : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) =>
        decide ((trimZeros x.2.2).length < x.1.2.1.length))
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) encBool :=
    ComputableInPolyTime.unary_lt' hr_len hb_len
  have hn1 : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) => x.1.1.2 + 1)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) encUnary :=
    ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)
  have hcond4 : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) =>
        decide (x.1.1.2 + 1 < (trimZeros x.2.2).length))
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) encBool :=
    ComputableInPolyTime.unary_lt' hn1 hr_len
  have hcond : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) =>
        x.1.1.1 ≤ 1 || x.1.2.1.isEmpty || (trimZeros x.2.2).length < x.1.2.1.length ||
          x.1.1.2 + 1 < (trimZeros x.2.2).length)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) encBool := by
    have ha := ComputableInPolyTime.bool_or' hcond1 hcond2
    have hb' := ComputableInPolyTime.bool_or' ha hcond3
    exact ComputableInPolyTime.bool_or' hb' hcond4
  have hshift : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) =>
        (trimZeros x.2.2).length - x.1.2.1.length)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) encUnary :=
    ComputableInPolyTime.unary_sub.comp (hr_len.prod hb_len)
  have hlcR : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) =>
        (trimZeros x.2.2).getD ((trimZeros x.2.2).length - 1) 0)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) encNat := by
    have hidx : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) => (trimZeros x.2.2).length - 1)
        (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
          (encPair (encList encNat) (encList encNat))) encUnary :=
      ComputableInPolyTime.unary_sub' hr_len (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.listGetDWithInput hr hidx 0
  have hc : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) =>
        ((trimZeros x.2.2).getD ((trimZeros x.2.2).length - 1) 0 * x.1.2.2) % x.1.1.1)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hlcR hinvLc) hp
  have hrep : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) =>
        List.replicate ((trimZeros x.2.2).length - x.1.2.1.length) 0)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) (encList encNat) :=
    ComputableInPolyTime.replicate hshift (ComputableInPolyTime.const 0)
  have htermQ : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) =>
        List.replicate ((trimZeros x.2.2).length - x.1.2.1.length) 0 ++
          [((trimZeros x.2.2).getD ((trimZeros x.2.2).length - 1) 0 * x.1.2.2) % x.1.1.1])
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp
      (hrep.prod
        ((ComputableInPolyTime.cons encNat).comp (hc.prod (ComputableInPolyTime.const []))))
  have hscaledB : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) =>
        x.1.2.1.map fun y =>
          (((trimZeros x.2.2).getD ((trimZeros x.2.2).length - 1) 0 * x.1.2.2) % x.1.1.1 * y) %
            x.1.1.1)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hb ?_
    exact ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (hc.comp (ComputableInPolyTime.fst _ encNat))
        (ComputableInPolyTime.snd _ encNat))
      (hp.comp (ComputableInPolyTime.fst _ encNat))
  have htermB : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) =>
        List.replicate ((trimZeros x.2.2).length - x.1.2.1.length) 0 ++
          x.1.2.1.map fun y =>
            (((trimZeros x.2.2).getD ((trimZeros x.2.2).length - 1) 0 * x.1.2.2) % x.1.1.1 * y) %
              x.1.1.1)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp (hrep.prod hscaledB)
  have haddQ : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) =>
        (polyAddMod x.1.1.1 x.2.1
          (List.replicate ((trimZeros x.2.2).length - x.1.2.1.length) 0 ++
            [((trimZeros x.2.2).getD ((trimZeros x.2.2).length - 1) 0 * x.1.2.2) % x.1.1.1])).take
          (x.1.1.2 + 1))
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput
      (computableInPolyTime_polyAddMod' hp hq htermQ) hn1
  have hsubR : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) =>
        (polySubMod x.1.1.1 (trimZeros x.2.2)
          (List.replicate ((trimZeros x.2.2).length - x.1.2.1.length) 0 ++
            x.1.2.1.map fun y =>
              (((trimZeros x.2.2).getD ((trimZeros x.2.2).length - 1) 0 * x.1.2.2) % x.1.1.1 *
                y) % x.1.1.1)).take (x.1.1.2 + 1))
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat))) (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput
      (computableInPolyTime_polySubMod' hp hr htermB) hn1
  exact ComputableInPolyTime.ite hcond (hq.prod hr) (haddQ.prod hsubR)

private lemma polyDivStep_state_bounds (p n : ℕ) (a b : List ℕ) :
    let b' := polyNormalize p b
    let lcB := b'.getD (b'.length - 1) 0
    let invLc := BinaryGcd.modInv lcB p
    ∀ i : ℕ,
      let st := (polyDivStep p n b' invLc)^[i] (polyDivInit p n a)
      st.1.length ≤ n + 1 ∧ st.2.length ≤ n + 1 ∧
        (∀ z ∈ st.1, z ≤ p) ∧ (∀ z ∈ st.2, z ≤ p) := by
  intro b' lcB invLc i
  induction i with
  | zero =>
    dsimp only [Function.iterate_zero, id_eq]
    rw [polyDivInit_eq]
    by_cases hp1 : p ≤ 1
    · simp [hp1]
    · simp only [hp1, ite_false]
      have hp0 : 0 < p := by omega
      refine ⟨by simp, (List.length_take_le _ _).trans (by simp), by simp, ?_⟩
      intro z hz
      have hmem : z ∈ polyNormalize p a := List.mem_of_mem_take hz
      rw [polyNormalize_eq, trimZeros_eq, trimZeros_step_eq, List.mem_reverse] at hmem
      have hsub := List.IsSuffix.subset (List.dropWhile_suffix _) hmem
      rw [List.mem_reverse, List.mem_map] at hsub
      rcases hsub with ⟨y, _, rfl⟩
      exact (Nat.mod_lt _ hp0).le
  | succ i ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    rw [Function.iterate_succ_apply']
    set st := (polyDivStep p n b' invLc)^[i] (polyDivInit p n a)
    rw [polyDivStep_eq]
    by_cases hcond : p ≤ 1 || b'.isEmpty || (trimZeros st.2).length < b'.length ||
        n + 1 < (trimZeros st.2).length
    · simp only [hcond, ite_true]
      refine ⟨h1, (trimZeros_length_le st.2).trans h2, h3, fun z hz => ?_⟩
      rw [trimZeros_eq, trimZeros_step_eq, List.mem_reverse] at hz
      have hsub := List.IsSuffix.subset (List.dropWhile_suffix _) hz
      exact h4 z (List.mem_reverse.mp hsub)
    · simp only [hcond, Bool.false_eq_true, ite_false]
      have hp0 : 0 < p := by
        by_contra h
        have : p ≤ 1 := by omega
        simp [this] at hcond
      refine ⟨(List.length_take_le _ _).trans (by simp),
        (List.length_take_le _ _).trans (by simp), ?_, ?_⟩
      · intro z hz
        have hmem := List.mem_of_mem_take hz
        rw [polyAddMod_eq, trimZeros_eq, trimZeros_step_eq, List.mem_reverse] at hmem
        have hsub := List.IsSuffix.subset (List.dropWhile_suffix _) hmem
        rw [List.mem_reverse, List.mem_map] at hsub
        rcases hsub with ⟨k, _, rfl⟩
        exact (Nat.mod_lt _ hp0).le
      · intro z hz
        have hmem := List.mem_of_mem_take hz
        rw [polySubMod_eq, trimZeros_eq, trimZeros_step_eq, List.mem_reverse] at hmem
        have hsub := List.IsSuffix.subset (List.dropWhile_suffix _) hmem
        rw [List.mem_reverse, List.mem_map] at hsub
        rcases hsub with ⟨k, _, rfl⟩
        exact (Nat.mod_lt _ hp0).le

private theorem computableInPolyTime_polyDivRem :
    ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ × List ℕ => polyDivRem x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encPair encNat (encPair encUnary (encPair (encList encNat) (encList encNat))))
      (encPair (encList encNat) (encList encNat)) := by
  let encIn := encPair encNat (encPair encUnary (encPair (encList encNat) (encList encNat)))
  have hp : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ × List ℕ => x.1) encIn encNat :=
    ComputableInPolyTime.fst encNat _
  have hn : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ × List ℕ => x.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.snd encNat _)
  have ha : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ × List ℕ => x.2.2.1)
      encIn (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp
      ((ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.snd encNat _))
  have hb : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ × List ℕ => x.2.2.2)
      encIn (encList encNat) :=
    (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp
      ((ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.snd encNat _))
  let par : ℕ × ℕ × List ℕ × List ℕ → (ℕ × ℕ) × (List ℕ × ℕ) := fun x =>
    let b' := polyNormalize x.1 x.2.2.2
    ((x.1, x.2.1), (b', BinaryGcd.modInv (b'.getD (b'.length - 1) 0) x.1))
  have hpar : ComputableInPolyTime par encIn
      (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat)) := by
    have hb' := computableInPolyTime_polyNormalize' hp hb
    have hlcB : ComputableInPolyTime
        (fun x : ℕ × ℕ × List ℕ × List ℕ =>
          (polyNormalize x.1 x.2.2.2).getD ((polyNormalize x.1 x.2.2.2).length - 1) 0)
        encIn encNat :=
      ComputableInPolyTime.listGetDWithInput hb'
        (ComputableInPolyTime.unary_sub'
          ((ComputableInPolyTime.length_list encNat).comp hb')
          (ComputableInPolyTime.const 1)) 0
    have hinv : ComputableInPolyTime
        (fun x : ℕ × ℕ × List ℕ × List ℕ =>
          BinaryGcd.modInv
            ((polyNormalize x.1 x.2.2.2).getD ((polyNormalize x.1 x.2.2.2).length - 1) 0) x.1)
        encIn encNat :=
      ComputableInPolyTime.binary_modInv' hlcB hp
    exact ((hp.prod hn).prod (hb'.prod hinv))
  have hcount : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ × List ℕ => x.2.1 + 1)
      encIn encUnary :=
    ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)
  have hinit : ComputableInPolyTime
      (fun x : ℕ × ℕ × List ℕ × List ℕ => polyDivInit x.1 x.2.1 x.2.2.1)
      encIn (encPair (encList encNat) (encList encNat)) := by
    have hcond : ComputableInPolyTime
        (fun x : ℕ × ℕ × List ℕ × List ℕ => decide (x.1 ≤ 1)) encIn encBool :=
      ComputableInPolyTime.binary_le' hp (ComputableInPolyTime.const 1)
    have hthen : ComputableInPolyTime
        (fun _ : ℕ × ℕ × List ℕ × List ℕ => (([] : List ℕ), ([] : List ℕ)))
        encIn (encPair (encList encNat) (encList encNat)) :=
      ComputableInPolyTime.const ([], [])
    have helse : ComputableInPolyTime
        (fun x : ℕ × ℕ × List ℕ × List ℕ =>
          (([] : List ℕ), (polyNormalize x.1 x.2.2.1).take (x.2.1 + 1)))
        encIn (encPair (encList encNat) (encList encNat)) :=
      ComputableInPolyTime.prod (ComputableInPolyTime.const [])
        (ComputableInPolyTime.listTakeWithInput
          (computableInPolyTime_polyNormalize' hp ha) hcount)
    have heqInit :
        (fun x : ℕ × ℕ × List ℕ × List ℕ =>
          if decide (x.1 ≤ 1) then (([] : List ℕ), ([] : List ℕ))
          else (([] : List ℕ), (polyNormalize x.1 x.2.2.1).take (x.2.1 + 1))) =
        (fun x : ℕ × ℕ × List ℕ × List ℕ => polyDivInit x.1 x.2.1 x.2.2.1) := by
      funext x; simp only [polyDivInit_eq, decide_eq_true_eq]
    exact heqInit ▸ ComputableInPolyTime.ite hcond hthen helse
  have hbound : PolyBounded
      (fun x : ℕ × ℕ × List ℕ × List ℕ => (encIn x).length)
      (fun x : ℕ × ℕ × List ℕ × List ℕ =>
        3 * ((x.2.1 + 1) * (2 * (encNat x.1).length + 1)) + 1) :=
    ((PolyBounded.const 3).mul (polyBounded_encList_bound hp hn)).add (.const 1)
  have hstepDiv : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) =>
        (fun par st => polyDivStep par.1.1 par.1.2 par.2.1 par.2.2 st) x.1 x.2)
      (encPair (encPair (encPair encNat encUnary) (encPair (encList encNat) encNat))
        (encPair (encList encNat) (encList encNat)))
      (encPair (encList encNat) (encList encNat)) := by
    have heqStep :
        (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) =>
          polyDivStep x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2) =
        (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × (List ℕ × List ℕ) =>
          (fun (par : (ℕ × ℕ) × (List ℕ × ℕ)) st =>
            polyDivStep par.1.1 par.1.2 par.2.1 par.2.2 st) x.1 x.2) := by
      funext x; dsimp only
    exact heqStep ▸ computableInPolyTime_polyDivStep
  have hiter : ComputableInPolyTime
      (fun x : ℕ × ℕ × List ℕ × List ℕ =>
        ((fun (par : (ℕ × ℕ) × (List ℕ × ℕ)) st =>
          polyDivStep par.1.1 par.1.2 par.2.1 par.2.2 st) (par x))^[x.2.1 + 1]
          (polyDivInit x.1 x.2.1 x.2.2.1))
      encIn (encPair (encList encNat) (encList encNat)) := by
    refine ComputableInPolyTime.iterateWith
      (par := par) (count := fun x => x.2.1 + 1) (init := fun x => polyDivInit x.1 x.2.1 x.2.2.1)
      (step := fun par st => polyDivStep par.1.1 par.1.2 par.2.1 par.2.2 st)
      hpar hcount hinit hstepDiv hbound ?_
    intro x i _
    rcases polyDivStep_state_bounds x.1 x.2.1 x.2.2.1 x.2.2.2 i with ⟨h1, h2, h3, h4⟩
    set st := (polyDivStep x.1 x.2.1 (polyNormalize x.1 x.2.2.2)
      (BinaryGcd.modInv ((polyNormalize x.1 x.2.2.2).getD
        ((polyNormalize x.1 x.2.2.2).length - 1) 0) x.1))^[i] (polyDivInit x.1 x.2.1 x.2.2.1)
    have hb1 := length_encList_nat_le st.1 x.1 (x.2.1 + 1) h1 h3
    have hb2 := length_encList_nat_le st.2 x.1 (x.2.1 + 1) h2 h4
    rw [length_encPair]
    omega
  have heqRes :
      (fun x : ℕ × ℕ × List ℕ × List ℕ =>
        ((fun (par : (ℕ × ℕ) × (List ℕ × ℕ)) st =>
          polyDivStep par.1.1 par.1.2 par.2.1 par.2.2 st) (par x))^[x.2.1 + 1]
          (polyDivInit x.1 x.2.1 x.2.2.1)) =
      (fun x : ℕ × ℕ × List ℕ × List ℕ => polyDivRem x.1 x.2.1 x.2.2.1 x.2.2.2) := by
    funext x; dsimp only [par]; rw [polyDivRem_eq]
  exact heqRes ▸ hiter

private theorem computableInPolyTime_polyDivRem' {α : Type} {encIn : α ↪ List Bool}
    {p n : α → ℕ} {a b : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hn : ComputableInPolyTime n encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encNat))
    (hb : ComputableInPolyTime b encIn (encList encNat)) :
    ComputableInPolyTime (fun x => polyDivRem (p x) (n x) (a x) (b x))
      encIn (encPair (encList encNat) (encList encNat)) := by
  have heq :
      (fun x => (fun y : ℕ × ℕ × List ℕ × List ℕ => polyDivRem y.1 y.2.1 y.2.2.1 y.2.2.2)
        (p x, (n x, (a x, b x)))) =
      (fun x => polyDivRem (p x) (n x) (a x) (b x)) := by
    funext x; dsimp only
  exact heq ▸ computableInPolyTime_polyDivRem.comp' (hp.prod (hn.prod (ha.prod hb)))

private theorem computableInPolyTime_polyEeaStep :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
        polyEeaStep x.1.1 x.1.2 x.2)
      (encPair (encPair encNat encUnary)
        (encPair (encPair (encList encNat) (encList encNat))
          (encPair (encList encNat) (encList encNat))))
      (encPair (encPair (encList encNat) (encList encNat))
        (encPair (encList encNat) (encList encNat))) := by
  let encSt := encPair (encPair (encList encNat) (encList encNat))
    (encPair (encList encNat) (encList encNat))
  let encIn := encPair (encPair encNat encUnary) encSt
  have h1in := ComputableInPolyTime.fst (encPair encNat encUnary) encSt
  have h2in := ComputableInPolyTime.snd (encPair encNat encUnary) encSt
  have hp : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) => x.1.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encUnary).comp h1in
  have hn : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) => x.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd encNat encUnary).comp h1in
  have hrPair := (ComputableInPolyTime.fst (encPair (encList encNat) (encList encNat))
    (encPair (encList encNat) (encList encNat))).comp h2in
  have htPair := (ComputableInPolyTime.snd (encPair (encList encNat) (encList encNat))
    (encPair (encList encNat) (encList encNat))).comp h2in
  have hr₀ : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) => x.2.1.1)
      encIn (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp hrPair
  have hr₁ : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) => x.2.1.2)
      encIn (encList encNat) :=
    (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp hrPair
  have ht₀ : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) => x.2.2.1)
      encIn (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp htPair
  have ht₁ : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) => x.2.2.2)
      encIn (encList encNat) :=
    (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp htPair
  have hc1 : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) => decide (x.1.1 ≤ 1))
      encIn encBool :=
    ComputableInPolyTime.binary_le' hp (ComputableInPolyTime.const 1)
  have hc2 : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) => x.2.1.2.isEmpty)
      encIn encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp hr₁
  have hn1 : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) => x.1.2 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)
  have hc3 : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
        decide (x.1.2 + 1 < x.2.1.1.length)) encIn encBool :=
    ComputableInPolyTime.unary_lt' hn1 ((ComputableInPolyTime.length_list encNat).comp hr₀)
  have hc4 : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
        decide (x.1.2 + 1 < x.2.1.2.length)) encIn encBool :=
    ComputableInPolyTime.unary_lt' hn1 ((ComputableInPolyTime.length_list encNat).comp hr₁)
  have hc5 : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
        decide (x.1.2 + 1 < x.2.2.1.length)) encIn encBool :=
    ComputableInPolyTime.unary_lt' hn1 ((ComputableInPolyTime.length_list encNat).comp ht₀)
  have hc6 : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
        decide (x.1.2 + 1 < x.2.2.2.length)) encIn encBool :=
    ComputableInPolyTime.unary_lt' hn1 ((ComputableInPolyTime.length_list encNat).comp ht₁)
  have hcond : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
        x.1.1 ≤ 1 || x.2.1.2.isEmpty || x.1.2 + 1 < x.2.1.1.length ||
          x.1.2 + 1 < x.2.1.2.length || x.1.2 + 1 < x.2.2.1.length ||
          x.1.2 + 1 < x.2.2.2.length) encIn encBool := by
    have o1 := ComputableInPolyTime.bool_or' hc1 hc2
    have o2 := ComputableInPolyTime.bool_or' o1 hc3
    have o3 := ComputableInPolyTime.bool_or' o2 hc4
    have o4 := ComputableInPolyTime.bool_or' o3 hc5
    exact ComputableInPolyTime.bool_or' o4 hc6
  have hqr := computableInPolyTime_polyDivRem' hp hn hr₀ hr₁
  have hq : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
        (polyDivRem x.1.1 x.1.2 x.2.1.1 x.2.1.2).1) encIn (encList encNat) :=
    hqr.fst'
  have hr2 : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
        (polyDivRem x.1.1 x.1.2 x.2.1.1 x.2.1.2).2) encIn (encList encNat) :=
    hqr.snd'
  have htNext : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
        (polySubMod x.1.1 x.2.2.1
          (polyMulMod x.1.1 (polyDivRem x.1.1 x.1.2 x.2.1.1 x.2.1.2).1 x.2.2.2)).take (x.1.2 + 1))
      encIn (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput
      (computableInPolyTime_polySubMod' hp ht₀
        (computableInPolyTime_polyMulMod' hp hq ht₁)) hn1
  have hite := ComputableInPolyTime.ite hcond h2in
    ((hr₁.prod hr2).prod (ht₁.prod htNext))
  have heqEea :
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
        if x.1.1 ≤ 1 || x.2.1.2.isEmpty || x.1.2 + 1 < x.2.1.1.length ||
            x.1.2 + 1 < x.2.1.2.length || x.1.2 + 1 < x.2.2.1.length ||
            x.1.2 + 1 < x.2.2.2.length then
          x.2
        else
          ((x.2.1.2, (polyDivRem x.1.1 x.1.2 x.2.1.1 x.2.1.2).2),
            (x.2.2.2, (polySubMod x.1.1 x.2.2.1
              (polyMulMod x.1.1 (polyDivRem x.1.1 x.1.2 x.2.1.1 x.2.1.2).1 x.2.2.2)).take
              (x.1.2 + 1)))) =
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
        polyEeaStep x.1.1 x.1.2 x.2) := by
    funext x; rw [polyEeaStep_eq]
  exact heqEea ▸ hite

private lemma eeaStep_state_bounds (p n : ℕ) (a : List ℕ) (i : ℕ) :
    let st := (polyEeaStep p n)^[i] (eeaInit p n a)
    st.1.1.length ≤ n + 1 ∧ st.1.2.length ≤ n + 1 ∧
      st.2.1.length ≤ n + 1 ∧ st.2.2.length ≤ n + 1 ∧
      (∀ z ∈ st.1.1, z ≤ p) ∧ (∀ z ∈ st.1.2, z ≤ p) ∧
      (∀ z ∈ st.2.1, z ≤ p) ∧ (∀ z ∈ st.2.2, z ≤ p) := by
  induction i with
  | zero =>
    dsimp only [Function.iterate_zero, id_eq]
    rw [eeaInit_eq]
    by_cases hcond : p ≤ 1 || n = 0
    · simp [hcond]
    · simp only [hcond, Bool.false_eq_true, ite_false]
      have hp0 : 0 < p := by
        by_contra h
        have hp1 : p ≤ 1 := by omega
        simp [hp1] at hcond
      refine ⟨(List.length_take_le _ _).trans (by simp),
        (trimZeros_length_le _).trans
          (by simp only [List.length_map, List.length_take]
              exact Nat.min_le_left _ _ |>.trans (Nat.le_succ _)),
        by simp, by simp, ?_, ?_, by simp, ?_⟩
      · intro z hz
        have hmem := List.mem_of_mem_take hz
        rw [polyNormalize_eq, trimZeros_eq, trimZeros_step_eq, List.mem_reverse] at hmem
        have hsub := List.IsSuffix.subset (List.dropWhile_suffix _) hmem
        rw [List.mem_reverse, List.mem_map] at hsub
        rcases hsub with ⟨y, _, rfl⟩
        exact (Nat.mod_lt _ hp0).le
      · intro z hz
        rw [polyNormalize_eq, trimZeros_eq, trimZeros_step_eq, List.mem_reverse] at hz
        have hsub := List.IsSuffix.subset (List.dropWhile_suffix _) hz
        rw [List.mem_reverse, List.mem_map] at hsub
        rcases hsub with ⟨y, _, rfl⟩
        exact (Nat.mod_lt _ hp0).le
      · intro z hz
        rcases List.mem_singleton.mp hz with rfl
        exact (Nat.mod_lt _ hp0).le
  | succ i ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [Function.iterate_succ_apply']
    set st := (polyEeaStep p n)^[i] (eeaInit p n a)
    rw [polyEeaStep_eq]
    by_cases hcond : p ≤ 1 || st.1.2.isEmpty || n + 1 < st.1.1.length ||
        n + 1 < st.1.2.length || n + 1 < st.2.1.length || n + 1 < st.2.2.length
    · simp only [hcond, ite_true]
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    · simp only [hcond, Bool.false_eq_true, ite_false]
      have hp0 : 0 < p := by
        by_contra h
        have hp1 : p ≤ 1 := by omega
        simp [hp1] at hcond
      have hdiv := polyDivStep_state_bounds p n st.1.1 st.1.2 (n + 1)
      refine ⟨h2, hdiv.2.1, h4, (List.length_take_le _ _).trans (by simp), h6, hdiv.2.2.2, h8, ?_⟩
      intro z hz
      have hmem := List.mem_of_mem_take hz
      rw [polySubMod_eq, trimZeros_eq, trimZeros_step_eq, List.mem_reverse] at hmem
      have hsub := List.IsSuffix.subset (List.dropWhile_suffix _) hmem
      rw [List.mem_reverse, List.mem_map] at hsub
      rcases hsub with ⟨k, _, rfl⟩
      exact (Nat.mod_lt _ hp0).le

/-- Uniform polynomial-time computability of `invModPList` with binary modulus `p`,
unary degree `n`, and framed binary coefficient list `a`. -/
@[fun_prop]
theorem computableInPolyTime_invModPList :
    ComputableInPolyTime
      (fun x : ℕ × ℕ × List ℕ => invModPList x.1 x.2.1 x.2.2)
      (encPair encNat (encPair encUnary (encList encNat))) (encList encNat) := by
  let encIn := encPair encNat (encPair encUnary (encList encNat))
  let encSt := encPair (encPair (encList encNat) (encList encNat))
    (encPair (encList encNat) (encList encNat))
  have hid := (ComputableInPolyTime.id' : ComputableInPolyTime id encIn encIn)
  have hp := hid.fst'
  have hn := hid.snd'.fst'
  have ha := hid.snd'.snd'
  have hn1 : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ => x.2.1 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)
  have hcondMain : ComputableInPolyTime
      (fun x : ℕ × ℕ × List ℕ => x.1 ≤ 1 || x.2.1 = 0) encIn encBool := by
    have c1 := ComputableInPolyTime.binary_le' hp (ComputableInPolyTime.const 1)
    have c2 : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ => x.2.1 == 0) encIn encBool :=
      ComputableInPolyTime.unary_beq hn (ComputableInPolyTime.const 0)
    exact (ComputableInPolyTime.bool_or' c1 c2)
  have hzeros : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ => List.replicate x.2.1 0)
      encIn (encList encNat) :=
    ComputableInPolyTime.replicate hn (ComputableInPolyTime.const 0)
  have hinit : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ => eeaInit x.1 x.2.1 x.2.2)
      encIn encSt := by
    have hthen : ComputableInPolyTime
        (fun _ : ℕ × ℕ × List ℕ => ((([] : List ℕ), ([] : List ℕ)), (([], []))))
        encIn encSt :=
      ComputableInPolyTime.const (([], []), ([], []))
    have hcyc : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ => cyclotomicList x.2.1)
        encIn (encList encNat) :=
      computableInPolyTime_cyclotomicList.comp' hn
    have hr₀ : ComputableInPolyTime
        (fun x : ℕ × ℕ × List ℕ => (polyNormalize x.1 (cyclotomicList x.2.1)).take (x.2.1 + 1))
        encIn (encList encNat) :=
      ComputableInPolyTime.listTakeWithInput (computableInPolyTime_polyNormalize' hp hcyc) hn1
    have hr₁ : ComputableInPolyTime
        (fun x : ℕ × ℕ × List ℕ => polyNormalize x.1 (x.2.2.take x.2.1))
        encIn (encList encNat) :=
      computableInPolyTime_polyNormalize' hp (ComputableInPolyTime.listTakeWithInput ha hn)
    have h1mod : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ => 1 % x.1) encIn encNat :=
      ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1) hp
    have hnilNat : ComputableInPolyTime (fun _ : ℕ × ℕ × List ℕ => ([] : List ℕ))
        encIn (encList encNat) :=
      ComputableInPolyTime.const []
    have helse : ComputableInPolyTime
        (fun x : ℕ × ℕ × List ℕ =>
          (((polyNormalize x.1 (cyclotomicList x.2.1)).take (x.2.1 + 1),
            polyNormalize x.1 (x.2.2.take x.2.1)),
           (([] : List ℕ), [1 % x.1])))
        encIn encSt :=
      (hr₀.prod hr₁).prod (hnilNat.prod (ComputableInPolyTime.cons' h1mod hnilNat))
    have hite := ComputableInPolyTime.ite hcondMain hthen helse
    have heq : (fun x : ℕ × ℕ × List ℕ => eeaInit x.1 x.2.1 x.2.2) =
        (fun x : ℕ × ℕ × List ℕ =>
          if x.1 ≤ 1 || x.2.1 = 0 then (([], []), ([], []))
          else
            (((polyNormalize x.1 (cyclotomicList x.2.1)).take (x.2.1 + 1),
              polyNormalize x.1 (x.2.2.take x.2.1)),
             (([] : List ℕ), [1 % x.1]))) := by
      funext x
      rw [eeaInit_eq]
    exact heq ▸ hite
  have hbound : PolyBounded
      (fun x : ℕ × ℕ × List ℕ => (encIn x).length)
      (fun x : ℕ × ℕ × List ℕ =>
        9 * ((x.2.1 + 1) * (2 * (encNat x.1).length + 1)) + 8) :=
    ((PolyBounded.const 9).mul (polyBounded_encList_bound hp hn)).add (.const 8)
  have hstepEea : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
        (fun (par : ℕ × ℕ) st => polyEeaStep par.1 par.2 st) x.1 x.2)
      (encPair (encPair encNat encUnary) encSt) encSt := by
    have heqStep :
        (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
          polyEeaStep x.1.1 x.1.2 x.2) =
        (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
          (fun (par : ℕ × ℕ) st => polyEeaStep par.1 par.2 st) x.1 x.2) := by
      funext x; dsimp only
    exact heqStep ▸ computableInPolyTime_polyEeaStep
  have hres : ComputableInPolyTime
      (fun x : ℕ × ℕ × List ℕ =>
        ((fun (par : ℕ × ℕ) st => polyEeaStep par.1 par.2 st) (x.1, x.2.1))^[x.2.1 + 1]
          (eeaInit x.1 x.2.1 x.2.2))
      encIn encSt := by
    refine ComputableInPolyTime.iterateWith
      (par := fun x : ℕ × ℕ × List ℕ => (x.1, x.2.1))
      (count := fun x => x.2.1 + 1)
      (init := fun x => eeaInit x.1 x.2.1 x.2.2)
      (step := fun par st => polyEeaStep par.1 par.2 st)
      (hp.prod hn) hn1 hinit hstepEea hbound ?_
    intro x i _
    rcases eeaStep_state_bounds x.1 x.2.1 x.2.2 i with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    set st := (polyEeaStep x.1 x.2.1)^[i] (eeaInit x.1 x.2.1 x.2.2)
    have hb1 := length_encList_nat_le st.1.1 x.1 (x.2.1 + 1) h1 h5
    have hb2 := length_encList_nat_le st.1.2 x.1 (x.2.1 + 1) h2 h6
    have hb3 := length_encList_nat_le st.2.1 x.1 (x.2.1 + 1) h3 h7
    have hb4 := length_encList_nat_le st.2.2 x.1 (x.2.1 + 1) h4 h8
    change (encSt st).length ≤ _
    simp only [encSt, length_encPair]
    omega
  have hres0 : ComputableInPolyTime
      (fun x : ℕ × ℕ × List ℕ =>
        ((polyEeaStep x.1 x.2.1)^[x.2.1 + 1] (eeaInit x.1 x.2.1 x.2.2)))
      encIn encSt := by
    have heqRes0 :
        (fun x : ℕ × ℕ × List ℕ =>
          ((fun (par : ℕ × ℕ) st => polyEeaStep par.1 par.2 st) (x.1, x.2.1))^[x.2.1 + 1]
            (eeaInit x.1 x.2.1 x.2.2)) =
        (fun x : ℕ × ℕ × List ℕ =>
          ((polyEeaStep x.1 x.2.1)^[x.2.1 + 1] (eeaInit x.1 x.2.1 x.2.2))) := by
      funext x; dsimp only
    exact heqRes0 ▸ hres
  have hg : ComputableInPolyTime
      (fun x : ℕ × ℕ × List ℕ =>
        trimZeros ((polyEeaStep x.1 x.2.1)^[x.2.1 + 1] (eeaInit x.1 x.2.1 x.2.2)).1.1)
      encIn (encList encNat) :=
    computableInPolyTime_trimZeros' hres0.fst'.fst'
  have hglen : ComputableInPolyTime
      (fun x : ℕ × ℕ × List ℕ =>
        decide
          ((trimZeros ((polyEeaStep x.1 x.2.1)^[x.2.1 + 1] (eeaInit x.1 x.2.1 x.2.2)).1.1).length =
            1))
      encIn encBool :=
    ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list encNat).comp' hg)
      (ComputableInPolyTime.const 1)
  have hc0 : ComputableInPolyTime
      (fun x : ℕ × ℕ × List ℕ =>
        (trimZeros ((polyEeaStep x.1 x.2.1)^[x.2.1 + 1] (eeaInit x.1 x.2.1 x.2.2)).1.1).getD 0 0)
      encIn encNat :=
    ComputableInPolyTime.listGetDWithInput hg (ComputableInPolyTime.const 0) 0
  have hinvC : ComputableInPolyTime
      (fun x : ℕ × ℕ × List ℕ =>
        BinaryGcd.modInv
          ((trimZeros ((polyEeaStep x.1 x.2.1)^[x.2.1 + 1]
            (eeaInit x.1 x.2.1 x.2.2)).1.1).getD 0 0) x.1)
      encIn encNat :=
    ComputableInPolyTime.binary_modInv' hc0 hp
  have ht0 : ComputableInPolyTime
      (fun x : ℕ × ℕ × List ℕ =>
        ((polyEeaStep x.1 x.2.1)^[x.2.1 + 1] (eeaInit x.1 x.2.1 x.2.2)).2.1)
      encIn (encList encNat) :=
    hres0.snd'.fst'
  have hbranch : ComputableInPolyTime
      (fun x : ℕ × ℕ × List ℕ =>
        padCoeffs x.2.1
          (polyScaleMod x.1
            (BinaryGcd.modInv
              ((trimZeros ((polyEeaStep x.1 x.2.1)^[x.2.1 + 1]
                (eeaInit x.1 x.2.1 x.2.2)).1.1).getD 0 0) x.1)
            ((polyEeaStep x.1 x.2.1)^[x.2.1 + 1] (eeaInit x.1 x.2.1 x.2.2)).2.1))
      encIn (encList encNat) := by
    have heqPad :
        (fun x : ℕ × ℕ × List ℕ =>
          (fun y : ℕ × List ℕ => padCoeffs y.1 y.2)
            (x.2.1,
              polyScaleMod x.1
                (BinaryGcd.modInv
                  ((trimZeros ((polyEeaStep x.1 x.2.1)^[x.2.1 + 1]
                    (eeaInit x.1 x.2.1 x.2.2)).1.1).getD 0 0) x.1)
                ((polyEeaStep x.1 x.2.1)^[x.2.1 + 1] (eeaInit x.1 x.2.1 x.2.2)).2.1)) =
        (fun x : ℕ × ℕ × List ℕ =>
          padCoeffs x.2.1
            (polyScaleMod x.1
              (BinaryGcd.modInv
                ((trimZeros ((polyEeaStep x.1 x.2.1)^[x.2.1 + 1]
                  (eeaInit x.1 x.2.1 x.2.2)).1.1).getD 0 0) x.1)
              ((polyEeaStep x.1 x.2.1)^[x.2.1 + 1] (eeaInit x.1 x.2.1 x.2.2)).2.1)) := by
      funext x; dsimp only
    exact heqPad ▸ computableInPolyTime_padCoeffs.comp'
      (hn.prod (computableInPolyTime_polyScaleMod' hp hinvC ht0))
  have hinner := ComputableInPolyTime.ite hglen hbranch hzeros
  have heqMain :
      (fun x : ℕ × ℕ × List ℕ =>
        if x.1 ≤ 1 || x.2.1 = 0 then List.replicate x.2.1 0
        else
          if decide
              ((trimZeros ((polyEeaStep x.1 x.2.1)^[x.2.1 + 1]
                (eeaInit x.1 x.2.1 x.2.2)).1.1).length = 1) then
            padCoeffs x.2.1
              (polyScaleMod x.1
                (BinaryGcd.modInv
                  ((trimZeros ((polyEeaStep x.1 x.2.1)^[x.2.1 + 1]
                    (eeaInit x.1 x.2.1 x.2.2)).1.1).getD 0 0) x.1)
                ((polyEeaStep x.1 x.2.1)^[x.2.1 + 1] (eeaInit x.1 x.2.1 x.2.2)).2.1)
          else List.replicate x.2.1 0) =
      (fun x : ℕ × ℕ × List ℕ => invModPList x.1 x.2.1 x.2.2) := by
    funext x; rw [invModPList_eq]; simp only [decide_eq_true_eq]
  exact heqMain ▸ ComputableInPolyTime.ite hcondMain hzeros hinner

/-- Compositional polynomial-time certificate for `invModPList`. -/
@[fun_prop]
theorem computableInPolyTime_invModPList' {α : Type} {encIn : α ↪ List Bool}
    {p n : α → ℕ} {a : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hn : ComputableInPolyTime n encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encNat)) :
    ComputableInPolyTime (fun x => invModPList (p x) (n x) (a x)) encIn (encList encNat) := by
  have heq :
      (fun x => (fun y : ℕ × ℕ × List ℕ => invModPList y.1 y.2.1 y.2.2) (p x, (n x, a x))) =
      (fun x => invModPList (p x) (n x) (a x)) := by
    funext x; dsimp only
  exact heq ▸ computableInPolyTime_invModPList.comp' (hp.prod (hn.prod ha))

end Papers.arxiv_2401_14076
