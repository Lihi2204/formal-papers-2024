module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystyna Mruczek-Nasieniewska, Mateusz
   Klonowski, "Decomposition of P{\l}onka sums into direct systems", arXiv:2402.14681,
   https://arxiv.org/abs/2402.14681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14681.DecompositionTheorem

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Section 5: Binary Language and Figure 1 Frame Classification

This module sets up the shared infrastructure for Section 5 of Mruczek-Nasieniewska and
Klonowski, *Decomposition of Płonka sums into direct systems* (`arXiv:2402.14681`).

## Main declarations

- `sec5Lang`, `sec5_hasArityGE2`: binary algebraic language with a single binary operation `*`
  and no constants or relations.
- `mkSec5IsoSub`, `mkSec5Hom`, `sec5_hom_map_op`, `sec5_isPHom_of_lt`, `op_mem_of_mem`,
  `mem_of_op_mem`: reusable constructors and elimination lemmas for binary `sec5Lang`-structures.
- `fig1Le`, `fig1FrameList`, `fig1FrameList_length`, `fig1FrameList_nodup`,
  `mem_fig1FrameList_iff`, `fig1_isolatedFrame_iff`, `fig1_frame_eq_image`: complete
  classification of the 27 frames of isolated algebras over the 6-element poset shared by `A₇`
  and `A₈`.

## Source correspondence

- Section 5, Step 1.2 and Figure 1 (`Spl-frames`, `main.tex:893–1458`): `fig1Le`, `fig1FrameList`,
  `fig1FrameList_length`, `fig1FrameList_nodup`, `mem_fig1FrameList_iff`, `fig1MkFrame`,
  `fig1_isolatedFrame_iff`, `fig1_frame_eq_image`.

The concrete analyses of algebras `A₇` and `A₈` are formalized in
`Papers.«arxiv-2402.14681».Section5A7` and `Papers.«arxiv-2402.14681».Section5A8`, respectively.
-/

public section

namespace Papers.arxiv_2402_14681

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section LanguageAndHelpers

/-- Binary algebraic language with a single binary operation symbol `*` and no constants or
relations. -/
@[expose] def sec5Lang : Language.{0, 0} where
  Functions n := if n = 2 then PUnit else Empty
  Relations _ := Empty

instance : sec5Lang.IsAlgebraic := fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance : IsEmpty sec5Lang.Constants := inferInstanceAs (IsEmpty Empty)

/-- The language `sec5Lang` has an operation symbol of arity at least `2`. -/
theorem sec5_hasArityGE2 : HasArityGE2 sec5Lang :=
  ⟨2, le_rfl, ⟨PUnit.unit⟩⟩

/-- Construct an isolated subalgebra of a binary `sec5Lang`-structure from closure, nonemptiness,
and backward isolatedness. -/
def mkSec5IsoSub {M : Type} [sec5Lang.Structure M] (op : M → M → M)
    (hop : ∀ a : Fin 2 → M, funMap (L := sec5Lang) (n := 2) PUnit.unit a = op (a 0) (a 1))
    (P : M → Prop) (hclosed : ∀ x y, P x → P y → P (op x y))
    (hne : ∃ x, P x) (hback : ∀ x y, P (op x y) → P x ∧ P y) :
    IsoSub sec5Lang M where
  toSubstructure :=
    { carrier := {x | P x}
      fun_mem := fun {n} fn a ha ↦ by
        match n, fn with
        | 2, PUnit.unit =>
          change P (funMap (L := sec5Lang) (n := 2) PUnit.unit a)
          rw [hop]
          exact hclosed (a 0) (a 1) (ha 0) (ha 1)
        | 0, fn | 1, fn | _ + 3, fn => exact Empty.elim fn }
  isIsolated := isIsolated_of_mem_of_funMap_mem hne fun {n} fn a hfa i ↦ by
    match n, fn with
    | 2, PUnit.unit =>
      change P (funMap (L := sec5Lang) (n := 2) PUnit.unit a) at hfa
      rw [hop] at hfa
      fin_cases i
      · exact (hback (a 0) (a 1) hfa).1
      · exact (hback (a 0) (a 1) hfa).2
    | 0, fn | 1, fn | _ + 3, fn => exact Empty.elim fn

theorem mem_mkSec5IsoSub {M : Type} [sec5Lang.Structure M] (op : M → M → M)
    (hop : ∀ a : Fin 2 → M, funMap (L := sec5Lang) (n := 2) PUnit.unit a = op (a 0) (a 1))
    (P : M → Prop) (hclosed : ∀ x y, P x → P y → P (op x y))
    (hne : ∃ x, P x) (hback : ∀ x y, P (op x y) → P x ∧ P y) (x : M) :
    x ∈ mkSec5IsoSub op hop P hclosed hne hback ↔ P x := by
  unfold mkSec5IsoSub
  rfl

/-- Construct a `sec5Lang`-homomorphism between substructures from a carrier map preserving `op`. -/
def mkSec5Hom {M : Type} [sec5Lang.Structure M] (op : M → M → M)
    (hop : ∀ a : Fin 2 → M, funMap (L := sec5Lang) (n := 2) PUnit.unit a = op (a 0) (a 1))
    {B C : sec5Lang.Substructure M} (g : M → M)
    (hmem : ∀ x, x ∈ B → g x ∈ C)
    (hmap : ∀ x y, x ∈ B → y ∈ B → g (op x y) = op (g x) (g y)) :
    B →[sec5Lang] C where
  toFun x := ⟨g x.1, hmem x.1 x.2⟩
  map_fun' {n} fn x := by
    match n, fn with
    | 2, PUnit.unit =>
      apply Subtype.ext
      change g (funMap (L := sec5Lang) (n := 2) PUnit.unit (fun r ↦ (x r : M))) =
        funMap (L := sec5Lang) (n := 2) PUnit.unit (fun r ↦ g (x r : M))
      rw [hop, hop]
      exact hmap (x 0).1 (x 1).1 (x 0).2 (x 1).2
    | 0, fn | 1, fn | _ + 3, fn => exact Empty.elim fn
  map_rel' {n} r := Empty.elim r

@[simp] theorem mkSec5Hom_apply {M : Type} [sec5Lang.Structure M] (op : M → M → M)
    (hop : ∀ a : Fin 2 → M, funMap (L := sec5Lang) (n := 2) PUnit.unit a = op (a 0) (a 1))
    {B C : sec5Lang.Substructure M} (g : M → M)
    (hmem : ∀ x, x ∈ B → g x ∈ C)
    (hmap : ∀ x y, x ∈ B → y ∈ B → g (op x y) = op (g x) (g y)) (x : B) :
    (mkSec5Hom op hop g hmem hmap x : M) = g x.1 := by
  unfold mkSec5Hom
  rfl

theorem sec5_hom_map_op {M : Type} [sec5Lang.Structure M] (op : M → M → M)
    (hop : ∀ a : Fin 2 → M, funMap (L := sec5Lang) (n := 2) PUnit.unit a = op (a 0) (a 1))
    {B C : sec5Lang.Substructure M} (φ : B →[sec5Lang] C) {x y z : B} (hz : z.1 = op x.1 y.1) :
    (φ z : M) = op (φ x : M) (φ y : M) := by
  have h : z = funMap (L := sec5Lang) (n := 2) PUnit.unit ![x, y] := by
    apply Subtype.ext
    change z.1 = funMap (L := sec5Lang) (n := 2) PUnit.unit (fun r ↦ (![x, y] r : M))
    rw [hop]
    exact hz
  rw [h]
  have hm := congrArg Subtype.val (φ.map_fun (n := 2) PUnit.unit ![x, y])
  change (φ (funMap (L := sec5Lang) (n := 2) PUnit.unit ![x, y]) : M) =
    funMap (L := sec5Lang) (n := 2) PUnit.unit (fun r ↦ (φ (![x, y] r) : M)) at hm
  rw [hop] at hm
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hm

theorem sec5_isPHom_of_lt {M : Type} [sec5Lang.Structure M] (op : M → M → M)
    (hop : ∀ a : Fin 2 → M, funMap (L := sec5Lang) (n := 2) PUnit.unit a = op (a 0) (a 1))
    {ι : Type*} [PartialOrder ι] (A : ι → sec5Lang.Substructure M)
    {i j : ι} (hlt : i < j) (φ : A i →[sec5Lang] A j)
    (h : ∀ x y : M, (∃ k : ι, j ≤ k ∧ op x y ∈ A k) →
      op x y = op (piecewiseFun φ x) (piecewiseFun φ y)) :
    IsPHom A φ := by
  refine ⟨hlt.le, fun heq ↦ absurd heq (ne_of_lt hlt), fun _ {n} fn a hk ↦ ?_⟩
  match n, fn with
  | 2, PUnit.unit =>
    rw [hop] at hk ⊢
    simpa [hop] using h (a 0) (a 1) hk
  | 0, fn | 1, fn | _ + 3, fn => exact Empty.elim fn

theorem op_mem_of_mem {M : Type} [sec5Lang.Structure M] (op : M → M → M)
    (hop : ∀ a : Fin 2 → M, funMap (L := sec5Lang) (n := 2) PUnit.unit a = op (a 0) (a 1))
    (B : IsoSub sec5Lang M) (x y : M) (hx : x ∈ B) (hy : y ∈ B) : op x y ∈ B := by
  have h := B.toSubstructure.fun_mem (n := 2) PUnit.unit ![x, y] (fun r ↦ by
    fin_cases r
    · exact hx
    · exact hy)
  change funMap (L := sec5Lang) (n := 2) PUnit.unit ![x, y] ∈ B at h
  rwa [hop] at h

theorem mem_of_op_mem {M : Type} [sec5Lang.Structure M] (op : M → M → M)
    (hop : ∀ a : Fin 2 → M, funMap (L := sec5Lang) (n := 2) PUnit.unit a = op (a 0) (a 1))
    (B : IsoSub sec5Lang M) (x y : M) (hxy : op x y ∈ B) : x ∈ B ∧ y ∈ B := by
  have h : funMap (L := sec5Lang) (n := 2) PUnit.unit ![x, y] ∈ B.toSubstructure := by
    rw [hop]; exact hxy
  exact ⟨B.isIsolated.mem_of_funMap_mem (n := 2) PUnit.unit ![x, y] h 0,
    B.isIsolated.mem_of_funMap_mem (n := 2) PUnit.unit ![x, y] h 1⟩

end LanguageAndHelpers

section Step1PosetAndFrames

/-- Order relation on `Fin 6` corresponding to inclusion among the six isolated subalgebras
`A¹..A⁶` of both `A₇` and `A₈`: `0, 1 < 2 < 3, 4 < 5`. -/
@[expose] def fig1Le (i j : Fin 6) : Prop :=
  i = j ∨ j = 5 ∨ (i.val ≤ 1 ∧ 2 ≤ j.val) ∨ (i = 2 ∧ 3 ≤ j.val)

instance : DecidableRel fig1Le := fun i j ↦ by
  unfold fig1Le
  infer_instance

/-- The 27 frames of isolated algebras over the 6-element poset `fig1Le`, listed in order
`(1)` through `(27)` with `0..5` representing `A¹..A⁶`. -/
@[expose] def fig1FrameList : List (Finset (Fin 6)) :=
  [ {0, 1, 2, 3, 4, 5}, {0, 1, 2, 4, 5}, {0, 1, 2, 3, 5}, {1, 2, 3, 4, 5},
    {0, 2, 3, 4, 5}, {1, 2, 4, 5}, {0, 2, 4, 5}, {1, 2, 3, 5},
    {0, 2, 3, 5}, {0, 1, 2, 5}, {0, 1, 4, 5}, {0, 1, 3, 5},
    {1, 2, 5}, {0, 2, 5}, {1, 4, 5}, {0, 4, 5},
    {2, 4, 5}, {1, 3, 5}, {0, 3, 5}, {2, 3, 5},
    {2, 3, 4, 5}, {0, 1, 5}, {1, 5}, {0, 5},
    {2, 5}, {4, 5}, {3, 5} ]

theorem fig1FrameList_length : fig1FrameList.length = 27 := by decide

theorem fig1FrameList_nodup : fig1FrameList.Nodup := by decide

/-- Combinatorial characterization of the 27 frames: a subset `S ⊆ Fin 6` belongs to
`fig1FrameList` iff it contains `5` (top), at least one proper element, and `2` whenever it
contains both `3` and `4`. -/
theorem mem_fig1FrameList_iff (S : Finset (Fin 6)) :
    S ∈ fig1FrameList ↔ (5 ∈ S ∧ (∃ i ∈ S, i ≠ 5) ∧ (3 ∈ S → 4 ∈ S → 2 ∈ S)) := by
  revert S; decide

private lemma fig1_exists_sup (S : Finset (Fin 6)) (h5 : 5 ∈ S) (h34 : 3 ∈ S → 4 ∈ S → 2 ∈ S)
    (a : Fin 6) (ha : a ∈ S) (b : Fin 6) (hb : b ∈ S) :
    ∃ c ∈ S, fig1Le a c ∧ fig1Le b c ∧ ∀ d ∈ S, fig1Le a d → fig1Le b d → fig1Le c d := by
  by_cases hab : fig1Le a b
  · exact ⟨b, hb, hab, (by decide : ∀ x : Fin 6, fig1Le x x) b, fun _ _ _ hbd ↦ hbd⟩
  · by_cases hba : fig1Le b a
    · exact ⟨a, ha, (by decide : ∀ x : Fin 6, fig1Le x x) a, hba, fun _ _ had _ ↦ had⟩
    · have hcase : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) :=
        (by decide : ∀ a b : Fin 6, ¬fig1Le a b → ¬fig1Le b a →
          (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)) a b hab hba
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases h2 : (2 : Fin 6) ∈ S
        · exact ⟨2, h2, by decide, by decide, fun d _ h0 h1 ↦
            (by decide : ∀ d : Fin 6, fig1Le 0 d → fig1Le 1 d → fig1Le 2 d) d h0 h1⟩
        · by_cases h3 : (3 : Fin 6) ∈ S
          · have h4 : (4 : Fin 6) ∉ S := fun h4 ↦ h2 (h34 h3 h4)
            exact ⟨3, h3, by decide, by decide, fun d hd h0 h1 ↦
              (by decide : ∀ d : Fin 6, d ≠ 2 → d ≠ 4 → fig1Le 0 d → fig1Le 1 d → fig1Le 3 d)
                d (fun h ↦ h2 (h ▸ hd)) (fun h ↦ h4 (h ▸ hd)) h0 h1⟩
          · by_cases h4 : (4 : Fin 6) ∈ S
            · exact ⟨4, h4, by decide, by decide, fun d hd h0 h1 ↦
                (by decide : ∀ d : Fin 6, d ≠ 2 → d ≠ 3 → fig1Le 0 d → fig1Le 1 d → fig1Le 4 d)
                  d (fun h ↦ h2 (h ▸ hd)) (fun h ↦ h3 (h ▸ hd)) h0 h1⟩
            · exact ⟨5, h5, by decide, by decide, fun d hd h0 h1 ↦
                (by decide : ∀ d : Fin 6, d ≠ 2 → d ≠ 3 → d ≠ 4 →
                  fig1Le 0 d → fig1Le 1 d → fig1Le 5 d)
                  d (fun h ↦ h2 (h ▸ hd)) (fun h ↦ h3 (h ▸ hd)) (fun h ↦ h4 (h ▸ hd)) h0 h1⟩
      · by_cases h2 : (2 : Fin 6) ∈ S
        · exact ⟨2, h2, by decide, by decide, fun d _ h1 h0 ↦
            (by decide : ∀ d : Fin 6, fig1Le 1 d → fig1Le 0 d → fig1Le 2 d) d h1 h0⟩
        · by_cases h3 : (3 : Fin 6) ∈ S
          · have h4 : (4 : Fin 6) ∉ S := fun h4 ↦ h2 (h34 h3 h4)
            exact ⟨3, h3, by decide, by decide, fun d hd h1 h0 ↦
              (by decide : ∀ d : Fin 6, d ≠ 2 → d ≠ 4 → fig1Le 1 d → fig1Le 0 d → fig1Le 3 d)
                d (fun h ↦ h2 (h ▸ hd)) (fun h ↦ h4 (h ▸ hd)) h1 h0⟩
          · by_cases h4 : (4 : Fin 6) ∈ S
            · exact ⟨4, h4, by decide, by decide, fun d hd h1 h0 ↦
                (by decide : ∀ d : Fin 6, d ≠ 2 → d ≠ 3 → fig1Le 1 d → fig1Le 0 d → fig1Le 4 d)
                  d (fun h ↦ h2 (h ▸ hd)) (fun h ↦ h3 (h ▸ hd)) h1 h0⟩
            · exact ⟨5, h5, by decide, by decide, fun d hd h1 h0 ↦
                (by decide : ∀ d : Fin 6, d ≠ 2 → d ≠ 3 → d ≠ 4 →
                  fig1Le 1 d → fig1Le 0 d → fig1Le 5 d)
                  d (fun h ↦ h2 (h ▸ hd)) (fun h ↦ h3 (h ▸ hd)) (fun h ↦ h4 (h ▸ hd)) h1 h0⟩
      · exact ⟨5, h5, by decide, by decide, fun d _ h3 h4 ↦
          (by decide : ∀ d : Fin 6, fig1Le 3 d → fig1Le 4 d → fig1Le 5 d) d h3 h4⟩
      · exact ⟨5, h5, by decide, by decide, fun d _ h4 h3 ↦
          (by decide : ∀ d : Fin 6, fig1Le 4 d → fig1Le 3 d → fig1Le 5 d) d h4 h3⟩

/-- Construct an `IsolatedFrame` directly with `carrier = e '' S` for any listed frame `S`. -/
def fig1MkFrame {M : Type} [sec5Lang.Structure M] [Nonempty M]
    (e : Fin 6 → IsoSub sec5Lang M)
    (hinj : Function.Injective e) (hsurj : Function.Surjective e)
    (htop : e 5 = ⊤) (hle : ∀ i j, e i ≤ e j ↔ fig1Le i j)
    (S : Finset (Fin 6)) (h5 : 5 ∈ S) (hne : ∃ i ∈ S, i ≠ 5) (h34 : 3 ∈ S → 4 ∈ S → 2 ∈ S) :
    IsolatedFrame sec5Lang M where
  carrier := e '' (S : Set (Fin 6))
  nontrivial := by
    obtain ⟨i, hiS, hi5⟩ := hne
    exact ⟨e i, ⟨i, hiS, rfl⟩, e 5, ⟨5, h5, rfl⟩, fun h ↦ hi5 (hinj h)⟩
  exists_sup := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hcS, hac, hbc, hmin⟩ := fig1_exists_sup S h5 h34 a ha b hb
    refine ⟨e c, ⟨c, hcS, rfl⟩, (hle a c).mpr hac, (hle b c).mpr hbc, ?_⟩
    rintro _ ⟨d, hd, rfl⟩ had hbd
    exact (hle c d).mpr (hmin d hd ((hle a d).mp had) ((hle b d).mp hbd))
  top_mem := ⟨5, h5, htop⟩
  iInf_mem {m} f B hB := by
    obtain ⟨b, rfl⟩ := hsurj B
    have hex : ∀ r : Fin (m + 1), ∃ idx : Fin 6, idx ∈ S ∧ e idx = (f r).1 := fun r ↦ (f r).2
    choose idx hidxS hidxEq using hex
    by_cases hhit : ∃ r : Fin (m + 1), idx r = b
    · obtain ⟨r, hr⟩ := hhit
      exact ⟨b, hr ▸ hidxS r, rfl⟩
    · push Not at hhit
      have hblt : ∀ r : Fin (m + 1), fig1Le b (idx r) ∧ b ≠ idx r := fun r ↦ by
        refine ⟨(hle b (idx r)).mp ?_, (hhit r).symm⟩
        intro x hx
        have hx' : x ∈ ⋂ s : Fin (m + 1), ((f s).1 : Set M) := hB ▸ hx
        exact hidxEq r ▸ Set.mem_iInter.mp hx' r
      have hsub : ∀ c : Fin 6, (∀ r : Fin (m + 1), fig1Le c (idx r)) → fig1Le c b := fun c hc ↦ by
        rw [← hle]
        intro x hx
        change x ∈ (e b : Set M)
        rw [hB, Set.mem_iInter]
        intro r
        rw [← hidxEq r]
        exact (hle c (idx r)).mpr (hc r) hx
      fin_cases b
      · exfalso
        have h2 : fig1Le 2 0 := hsub 2 fun r ↦
          (by decide : ∀ j : Fin 6, fig1Le 0 j ∧ 0 ≠ j → fig1Le 2 j) (idx r) (hblt r)
        exact absurd h2 (by decide)
      · exfalso
        have h2 : fig1Le 2 1 := hsub 2 fun r ↦
          (by decide : ∀ j : Fin 6, fig1Le 1 j ∧ 1 ≠ j → fig1Le 2 j) (idx r) (hblt r)
        exact absurd h2 (by decide)
      · by_cases h3 : ∃ r, idx r = 3
        · by_cases h4 : ∃ r, idx r = 4
          · obtain ⟨r3, hr3⟩ := h3
            obtain ⟨r4, hr4⟩ := h4
            exact ⟨2, h34 (hr3 ▸ hidxS r3) (hr4 ▸ hidxS r4), rfl⟩
          · exfalso
            push Not at h4
            have h32 : fig1Le 3 2 := hsub 3 fun r ↦
              (by decide : ∀ j : Fin 6, fig1Le 2 j ∧ 2 ≠ j → j ≠ 4 → fig1Le 3 j)
                (idx r) (hblt r) (h4 r)
            exact absurd h32 (by decide)
        · exfalso
          push Not at h3
          have h42 : fig1Le 4 2 := hsub 4 fun r ↦
            (by decide : ∀ j : Fin 6, fig1Le 2 j ∧ 2 ≠ j → j ≠ 3 → fig1Le 4 j)
              (idx r) (hblt r) (h3 r)
          exact absurd h42 (by decide)
      · exfalso
        have h53 : fig1Le 5 3 := hsub 5 fun r ↦
          (by decide : ∀ j : Fin 6, fig1Le 3 j ∧ 3 ≠ j → fig1Le 5 j) (idx r) (hblt r)
        exact absurd h53 (by decide)
      · exfalso
        have h54 : fig1Le 5 4 := hsub 5 fun r ↦
          (by decide : ∀ j : Fin 6, fig1Le 4 j ∧ 4 ≠ j → fig1Le 5 j) (idx r) (hblt r)
        exact absurd h54 (by decide)
      · exfalso
        exact (by decide : ∀ j : Fin 6, ¬(fig1Le 5 j ∧ 5 ≠ j)) (idx 0) (hblt 0)

theorem fig1MkFrame_carrier {M : Type} [sec5Lang.Structure M] [Nonempty M]
    (e : Fin 6 → IsoSub sec5Lang M)
    (hinj : Function.Injective e) (hsurj : Function.Surjective e)
    (htop : e 5 = ⊤) (hle : ∀ i j, e i ≤ e j ↔ fig1Le i j)
    (S : Finset (Fin 6)) (h5 : 5 ∈ S) (hne : ∃ i ∈ S, i ≠ 5) (h34 : 3 ∈ S → 4 ∈ S → 2 ∈ S) :
    (fig1MkFrame e hinj hsurj htop hle S h5 hne h34).carrier = e '' (S : Set (Fin 6)) := by
  unfold fig1MkFrame
  rfl

/-- Shared classification of frames for any algebra whose isolated subalgebra poset matches the
6-element poset `fig1Le`. -/
theorem fig1_isolatedFrame_iff {M : Type} [sec5Lang.Structure M] [Nonempty M]
    (e : Fin 6 → IsoSub sec5Lang M)
    (hinj : Function.Injective e) (hsurj : Function.Surjective e)
    (htop : e 5 = ⊤) (hle : ∀ i j, e i ≤ e j ↔ fig1Le i j)
    (hinter : (e 3 : Set M) ∩ (e 4 : Set M) = (e 2 : Set M)) (S : Finset (Fin 6)) :
    (∃ F : IsolatedFrame sec5Lang M, F.carrier = e '' (S : Set (Fin 6))) ↔ S ∈ fig1FrameList := by
  rw [mem_fig1FrameList_iff]
  constructor
  · rintro ⟨F, hF⟩
    have h5 : 5 ∈ S := by
      have ht : e 5 ∈ e '' (S : Set (Fin 6)) := hF ▸ htop.symm ▸ F.top_mem
      obtain ⟨j, hjS, hjeq⟩ := ht
      exact hinj hjeq ▸ hjS
    have hne : ∃ i ∈ S, i ≠ 5 := by
      obtain ⟨a, ha, b, hb, hab⟩ := F.nontrivial
      rw [hF] at ha hb
      obtain ⟨i, hiS, rfl⟩ := ha
      obtain ⟨j, hjS, rfl⟩ := hb
      by_cases hi5 : i = 5
      · exact ⟨j, hjS, fun hj5 ↦ hab (congrArg e (hi5.trans hj5.symm))⟩
      · exact ⟨i, hiS, hi5⟩
    refine ⟨h5, hne, fun h3 h4 ↦ ?_⟩
    have h3F : e 3 ∈ F.carrier := hF.symm ▸ ⟨3, h3, rfl⟩
    have h4F : e 4 ∈ F.carrier := hF.symm ▸ ⟨4, h4, rfl⟩
    let g : Fin 2 → F.carrier := ![⟨e 3, h3F⟩, ⟨e 4, h4F⟩]
    have h2F : e 2 ∈ F.carrier := F.iInf_mem g (e 2) (by
      rw [← hinter]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      refine ⟨fun ⟨hx3, hx4⟩ r ↦ ?_, fun hx ↦ ⟨hx 0, hx 1⟩⟩
      fin_cases r
      · exact hx3
      · exact hx4)
    rw [hF] at h2F
    obtain ⟨j, hjS, hjeq⟩ := h2F
    exact hinj hjeq ▸ hjS
  · rintro ⟨h5, hne, h34⟩
    exact ⟨fig1MkFrame e hinj hsurj htop hle S h5 hne h34,
      fig1MkFrame_carrier e hinj hsurj htop hle S h5 hne h34⟩

theorem fig1_frame_eq_image {M : Type} [sec5Lang.Structure M] [Nonempty M]
    (e : Fin 6 → IsoSub sec5Lang M)
    (hinj : Function.Injective e) (hsurj : Function.Surjective e)
    (htop : e 5 = ⊤) (hle : ∀ i j, e i ≤ e j ↔ fig1Le i j)
    (hinter : (e 3 : Set M) ∩ (e 4 : Set M) = (e 2 : Set M)) (F : IsolatedFrame sec5Lang M) :
    ∃ S ∈ fig1FrameList, F.carrier = e '' (S : Set (Fin 6)) := by
  classical
  let S : Finset (Fin 6) := Finset.univ.filter fun i ↦ e i ∈ F.carrier
  have hEq : F.carrier = e '' (S : Set (Fin 6)) := by
    ext B
    constructor
    · intro hB
      obtain ⟨i, rfl⟩ := hsurj B
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩, rfl⟩
    · rintro ⟨i, hiS, rfl⟩
      exact (Finset.mem_filter.mp hiS).2
  exact ⟨S, (fig1_isolatedFrame_iff e hinj hsurj htop hle hinter S).mp ⟨F, hEq⟩, hEq⟩

end Step1PosetAndFrames

end Papers.arxiv_2402_14681
