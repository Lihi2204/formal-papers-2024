module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliette Favereau, Mathieu Hoyrup, "Local
   generation of tilings: the even bicolor Wang tilesets", arXiv:2411.08939,
   https://arxiv.org/abs/2411.08939. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08939.Symmetry

import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Small, Unused-Corner, and Empty Even Orbits

Section 6 of `arXiv:2411.08939` (`content2.tex`, Tables 1–2, Sec. 6.1–6.8) with standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2411_08939.InL0.union`: binary union closure of `L^0_d`.
* `inL0_maskToTileset_{1,96,33,10,97,98,11,225,106,30}`: 10 minimal `L^0_2` orbits.
* `wangSubshift_maskToTileset_{3,35,7,39,14,15}`, `inL0_maskToTileset_{3,35,7,39,14,15}`:
  reductions and `L^0_2` membership for the 6 unused-corner orbits.
* `wangSubshift_maskToTileset_{2,6}_eq_empty`, `not_inL0_maskToTileset_{2,6}`,
  `not_inL1_maskToTileset_{2,6}`: empty orbits outside `L^0_2` and `L^1`.

## Source correspondence & errata

* `arXiv:2411.08939` (`content2.tex`, Section 6, Tables 1–2 and Sections 6.1–6.8).
* Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2411_08939

open Set SymbolicDynamics.FullShift

/-! ### General factor, periodicity, propagation, and union closure helpers -/

private theorem inL0_of_zdFactor {d : ℕ} {α₁ α₂ : Type}
    [TopologicalSpace α₁] [DiscreteTopology α₁] [Fintype α₁]
    [TopologicalSpace α₂] [DiscreteTopology α₂] [Fintype α₂]
    {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd d)} (hX : InL0 d X)
    (f : (Zd d → α₁) → (Zd d → α₂)) (hf_cont : Continuous f)
    (hf_mem : ∀ x ∈ X, f x ∈ Y)
    (hf_shift : ∀ (g : Zd d) (x : Zd d → α₁), shift g (f x) = f (shift g x))
    (hf_surj : ∀ y ∈ Y, ∃ x ∈ X, f x = y) : InL0 d Y := by
  let F : X → Y := fun x ↦ ⟨f x.1, hf_mem x.1 x.2⟩
  refine InL0.factor (f := F) hX
    ⟨⟨(hf_cont.comp continuous_subtype_val).subtype_mk _, fun g x ↦ ?_⟩, ?_⟩
  · exact Subtype.ext (hf_shift g x.1).symm
  · rintro ⟨y, hy⟩; obtain ⟨x, hx, rfl⟩ := hf_surj y hy; exact ⟨⟨x, hx⟩, rfl⟩

private theorem mem_periodicSubshift_zmultiples_of_step {d : ℕ} {α : Type*}
    [TopologicalSpace α] [T2Space α] {v : Zd d} {x : Zd d → α}
    (hstep : ∀ p : Zd d, x (p + v) = x p) :
    x ∈ periodicSubshift α (AddSubgroup.zmultiples v) := by
  intro p h hh; obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
  suffices hall : ∀ (q : Zd d) (m : ℤ), x (q + m • v) = x q from hall p k
  intro q m; induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show q + ((n : ℤ) + 1) • v = (q + (n : ℤ) • v) + v by rw [add_zsmul, one_zsmul, add_assoc],
      hstep, ih]
  | pred n ih =>
    have h1 := hstep (q + (-(n : ℤ) - 1) • v)
    rw [show (q + (-(n : ℤ) - 1) • v) + v = q + (-(n : ℤ)) • v by
      rw [add_assoc, ← add_one_zsmul, sub_add_cancel]] at h1
    exact h1.symm.trans ih

private theorem periodicSubshift_zmultiples_step {d : ℕ} {α : Type*}
    [TopologicalSpace α] [T2Space α] {v : Zd d} {x : Zd d → α}
    (hx : x ∈ periodicSubshift α (AddSubgroup.zmultiples v)) (p : Zd d) : x (p + v) = x p :=
  hx p v (AddSubgroup.mem_zmultiples v)

private theorem int_propag_iff {P : ℤ → Prop} (h0 : P 0)
    (hstep : ∀ k : ℤ, P k ↔ P (k + 1)) (i : ℤ) : P i := by
  induction i using Int.induction_on with
  | zero => exact h0
  | succ n ih => exact (hstep n).mp ih
  | pred n ih =>
    have h1 := hstep (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at h1; exact h1.mpr ih

private theorem nat_propag_step {P : ℤ → Prop} (a δ : ℤ) (ha : P a)
    (hstep : ∀ k : ℤ, P k → P (k + δ)) (n : ℕ) : P (a + (n : ℤ) * δ) := by
  induction n with
  | zero => simpa using ha
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]; exact hstep _ ih

private def coordVec (i : Fin 2) (k : ℤ) : Zd 2 := if i = 0 then vec2 k 0 else vec2 0 k
private def axisVec (i : Fin 2) : Zd 2 := coordVec i 1

private theorem coordVec_zero (i : Fin 2) : coordVec i 0 = 0 := by
  dsimp only [coordVec]; split_ifs <;> simp
private theorem coordVec_add_axis (i : Fin 2) (k : ℤ) :
    coordVec i (k + 1) = coordVec i k + axisVec i := by
  dsimp only [coordVec, axisVec]; split_ifs <;> rw [← vec2_add] <;> simp
private theorem coordVec01_decomp (p : Zd 2) : coordVec 0 (p 0) + coordVec 1 (p 1) = p := by
  dsimp only [coordVec]; ext j; fin_cases j <;> simp

private theorem zd2_eq_of_steps {α : Type*} {x y : Zd 2 → α} {f : Fin 2 → α → α}
    (hf : ∀ i a, f i (f i a) = a) (hx : ∀ i p, x (p + axisVec i) = f i (x p))
    (hy : ∀ i p, y (p + axisVec i) = f i (y p)) (h0 : x 0 = y 0) (p : Zd 2) : x p = y p := by
  have h1 : x (coordVec 0 (p 0)) = y (coordVec 0 (p 0)) :=
    int_propag_iff (P := fun k ↦ x (coordVec 0 k) = y (coordVec 0 k))
      (by simpa [coordVec_zero] using h0) (fun k ↦ by
        rw [coordVec_add_axis 0 k, hx, hy]
        exact ⟨fun hk ↦ by rw [hk],
          fun hk1 ↦ (hf 0 _).symm.trans ((congrArg (f 0) hk1).trans (hf 0 _))⟩) (p 0)
  have h2 := int_propag_iff (P := fun j ↦
      x (coordVec 0 (p 0) + coordVec 1 j) = y (coordVec 0 (p 0) + coordVec 1 j))
    (by simpa [coordVec_zero] using h1) (fun k ↦ by
      rw [coordVec_add_axis 1 k, ← add_assoc, hx, hy]
      exact ⟨fun hk ↦ by rw [hk],
        fun hk1 ↦ (hf 1 _).symm.trans ((congrArg (f 1) hk1).trans (hf 1 _))⟩) (p 1)
  rwa [coordVec01_decomp] at h2

/-- Binary union closure of `L^0_d`: if `X` and `Y` belong to `L^0_d`, then so does `X ⊔ Y`. -/
theorem InL0.union {d : ℕ} {α : Type} [TopologicalSpace α] [DiscreteTopology α] [Fintype α]
    {X Y : Subshift α (Zd d)} (hX : InL0 d X) (hY : InL0 d Y) : InL0 d (X ⊔ Y) := by
  obtain ⟨x₀, hx₀⟩ := hX.nonempty; obtain ⟨y₀, hy₀⟩ := hY.nonempty
  let Z := prodSubshift (prodSubshift X Y) (periodicSubshift Bool (⊤ : AddSubgroup (Zd d)))
  have hZ : InL0 d Z := (hX.prod hY).prod (InL0.periodic Bool (⊤ : AddSubgroup (Zd d)))
  let f : (Zd d → (α × α) × Bool) → (Zd d → α) :=
    fun z p ↦ if (z p).2 then (z p).1.1 else (z p).1.2
  refine inL0_of_zdFactor hZ f (continuous_pi fun p ↦ ?_) (fun z hz ↦ ?_)
    (fun _ _ ↦ rfl) (fun w hw ↦ ?_)
  · exact (continuous_of_discreteTopology (f := fun q : (α × α) × Bool ↦
      if q.2 then q.1.1 else q.1.2)).comp (continuous_apply p)
  · rcases hz with ⟨⟨hzX, hzY⟩, hzC⟩
    have hconst : ∀ p : Zd d, (z p).2 = (z 0).2 := fun p ↦ by
      simpa using hzC 0 p (AddSubgroup.mem_top p)
    by_cases hb : (z 0).2 = true
    · exact Or.inl ((show f z = fun p ↦ (z p).1.1 from
        funext fun p ↦ by simp [f, hconst p, hb]) ▸ hzX)
    · exact Or.inr ((show f z = fun p ↦ (z p).1.2 from
        funext fun p ↦ by simp [f, hconst p, hb]) ▸ hzY)
  · rcases hw with hwX | hwY
    · refine ⟨fun p ↦ ((w p, y₀ p), true), ⟨⟨hwX, hy₀⟩, fun _ _ _ ↦ rfl⟩, ?_⟩; ext p; simp [f]
    · refine ⟨fun p ↦ ((x₀ p, w p), false), ⟨⟨hx₀, hwY⟩, fun _ _ _ ↦ rfl⟩, ?_⟩; ext p; simp [f]

/-! ### Bitmask membership characterizations -/

private theorem mem_maskToTileset_iff {m : ℕ} {P : BicolorTile → Prop} [DecidablePred P]
    {t : BicolorTile}
    (h : (allBicolorTilesList.all fun s ↦ decide (s ∈ maskToTileset m ↔ P s)) = true) :
    t ∈ maskToTileset m ↔ P t :=
  decide_eq_true_iff.mp (List.all_eq_true.mp h t
    (by rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide))

private theorem mem_maskToTileset_1_iff {t : BicolorTile} :
    t ∈ maskToTileset 1 ↔ t = t0000 := by apply mem_maskToTileset_iff; decide
private theorem mem_maskToTileset_10_iff {t : BicolorTile} :
    t ∈ maskToTileset 10 ↔ t = t1100 ∨ t = t0011 := by apply mem_maskToTileset_iff; decide
private theorem mem_maskToTileset_11_iff {t : BicolorTile} :
    t ∈ maskToTileset 11 ↔ t = t0000 ∨ t = t1100 ∨ t = t0011 := by
  apply mem_maskToTileset_iff; decide
private theorem mem_maskToTileset_15_iff {t : BicolorTile} :
    t ∈ maskToTileset 15 ↔ t = t0000 ∨ t = t1100 ∨ t = t0110 ∨ t = t0011 := by
  apply mem_maskToTileset_iff; decide
private theorem mem_maskToTileset_30_iff {t : BicolorTile} :
    t ∈ maskToTileset 30 ↔ t = t1100 ∨ t = t0110 ∨ t = t0011 ∨ t = t1001 := by
  apply mem_maskToTileset_iff; decide
private theorem mem_maskToTileset_33_iff {t : BicolorTile} :
    t ∈ maskToTileset 33 ↔ t = t0000 ∨ t = t1010 := by apply mem_maskToTileset_iff; decide
private theorem mem_maskToTileset_96_iff {t : BicolorTile} :
    t ∈ maskToTileset 96 ↔ t = t1010 ∨ t = t0101 := by apply mem_maskToTileset_iff; decide
private theorem mem_maskToTileset_97_iff {t : BicolorTile} :
    t ∈ maskToTileset 97 ↔ t = t0000 ∨ t = t1010 ∨ t = t0101 := by
  apply mem_maskToTileset_iff; decide
private theorem mem_maskToTileset_98_iff {t : BicolorTile} :
    t ∈ maskToTileset 98 ↔ t = t1100 ∨ t = t1010 ∨ t = t0101 := by
  apply mem_maskToTileset_iff; decide
private theorem mem_maskToTileset_106_iff {t : BicolorTile} :
    t ∈ maskToTileset 106 ↔ t = t1100 ∨ t = t0011 ∨ t = t1010 ∨ t = t0101 := by
  apply mem_maskToTileset_iff; decide
private theorem mem_maskToTileset_225_iff {t : BicolorTile} :
    t ∈ maskToTileset 225 ↔ t = t0000 ∨ t = t1010 ∨ t = t0101 ∨ t = t1111 := by
  apply mem_maskToTileset_iff; decide

/-! ### The 10 remaining minimal `L^0_2` orbits -/

/-- Orbit `1` (`{t0000}`) belongs to `L^0_2` (unique constant configuration). -/
theorem inL0_maskToTileset_1 : InL0 2 (wangSubshift (maskToTileset 1 : Set BicolorTile)) :=
  InL0.countable
    ⟨fun _ ↦ t0000, fun _ ↦ Finset.mem_coe.mpr (mem_maskToTileset_1_iff.mpr rfl),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    (Set.Subsingleton.countable fun _ hx _ hy ↦ funext fun p ↦
      (mem_maskToTileset_1_iff.mp (Finset.mem_coe.mp (hx.1 p))).trans
        (mem_maskToTileset_1_iff.mp (Finset.mem_coe.mp (hy.1 p))).symm)

private theorem wangSubshift_96_subset {x : Zd 2 → BicolorTile}
    (hx : x ∈ wangSubshift (maskToTileset 96 : Set BicolorTile)) :
    x ∈ ({fun _ : Zd 2 ↦ t1010, fun _ : Zd 2 ↦ t0101} : Set (Zd 2 → BicolorTile)) := by
  have hmem : ∀ q, x q = t1010 ∨ x q = t0101 := fun q ↦
    mem_maskToTileset_96_iff.mp (Finset.mem_coe.mp (hx.1 q))
  have hhoriz : ∀ p : Zd 2, x (p + vec2 1 0) = x p := fun p ↦ by
    have hm := hx.2.1 p
    rcases hmem p with h | h <;> rcases hmem (p + vec2 1 0) with h1 | h1 <;>
      simp only [h, h1, t1010_def, t0101_def] at hm ⊢ <;> exact absurd hm (by decide)
  have hvert : ∀ p : Zd 2, x (p + vec2 0 1) = x p := fun p ↦ by
    have hm := hx.2.2 p
    rcases hmem p with h | h <;> rcases hmem (p + vec2 0 1) with h1 | h1 <;>
      simp only [h, h1, t1010_def, t0101_def] at hm ⊢ <;> exact absurd hm (by decide)
  have hconst : ∀ p : Zd 2, x p = x 0 := zd2_eq_of_steps (f := fun _ a ↦ a) (fun _ _ ↦ rfl)
    (fun i p ↦ match i with | 0 => hhoriz p | 1 => hvert p) (fun _ _ ↦ rfl) rfl
  rcases hmem 0 with h0 | h0 <;> [exact Or.inl (funext fun p ↦ (hconst p).trans h0);
    exact Or.inr (funext fun p ↦ (hconst p).trans h0)]

/-- Orbit `96` (`{t1010, t0101}`) belongs to `L^0_2` (two constant configurations). -/
theorem inL0_maskToTileset_96 : InL0 2 (wangSubshift (maskToTileset 96 : Set BicolorTile)) :=
  InL0.countable
    ⟨fun _ ↦ t1010, fun _ ↦ Finset.mem_coe.mpr (mem_maskToTileset_96_iff.mpr (Or.inl rfl)),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    (((finite_singleton (fun _ : Zd 2 ↦ t1010)).union
      (finite_singleton (fun _ : Zd 2 ↦ t0101))).countable.mono fun _ hx ↦
      wangSubshift_96_subset hx)

/-- Orbit `33` (`{t0000, t1010}`) belongs to `L^0_2` as a factor of the `(1, 0)`-periodic shift. -/
theorem inL0_maskToTileset_33 : InL0 2 (wangSubshift (maskToTileset 33 : Set BicolorTile)) := by
  let f : (Zd 2 → Bool) → (Zd 2 → BicolorTile) := fun b p ↦ if b p then t1010 else t0000
  refine inL0_of_zdFactor (InL0.periodic Bool (AddSubgroup.zmultiples (vec2 1 0))) f
    (continuous_pi fun p ↦ ?_) (fun b hb ↦ ?_) (fun _ _ ↦ rfl) (fun x hx ↦ ?_)
  · exact (continuous_of_discreteTopology (f := fun c : Bool ↦ if c then t1010 else t0000)).comp
      (continuous_apply p)
  · refine ⟨fun p ↦ Finset.mem_coe.mpr (mem_maskToTileset_33_iff.mpr ?_), fun p ↦ ?_, fun p ↦ ?_⟩
    · dsimp only [f]; cases b p <;> simp
    · dsimp only [f]; rw [periodicSubshift_zmultiples_step hb p]; cases b p <;> rfl
    · dsimp only [f]; cases b p <;> cases b (p + vec2 0 1) <;> rfl
  · refine ⟨fun p ↦ (x p).left, mem_periodicSubshift_zmultiples_of_step fun p ↦ ?_,
      funext fun p ↦ ?_⟩
    · have hm := hx.2.1 p
      rcases mem_maskToTileset_33_iff.mp (Finset.mem_coe.mp (hx.1 p)) with h | h <;>
        simp only [h, t0000_def, t1010_def] at hm ⊢ <;> exact hm.symm
    · rcases mem_maskToTileset_33_iff.mp (Finset.mem_coe.mp (hx.1 p)) with h | h <;>
        simp [f, h, t0000_def, t1010_def]

/-- Orbit `10` (`{t1100, t0011}`) belongs to `L^0_2` (two checkerboard configurations). -/
theorem inL0_maskToTileset_10 : InL0 2 (wangSubshift (maskToTileset 10 : Set BicolorTile)) := by
  let flip : BicolorTile → BicolorTile := fun t ↦ ⟨!t.left, !t.top, !t.right, !t.bottom⟩
  have hflip_inv : ∀ t : BicolorTile, flip (flip t) = t := fun t ↦ by
    rcases t with ⟨_, _, _, _⟩; simp [flip]
  let par : ℤ → Bool := fun s ↦ decide (s % 2 = 0)
  let chk : BicolorTile → Zd 2 → BicolorTile := fun t₀ p ↦ cond (par (p 0 + p 1)) t₀ (flip t₀)
  have hchk_step : ∀ (t₀ : BicolorTile) (s : ℤ),
      cond (par (s + 1)) t₀ (flip t₀) = flip (cond (par s) t₀ (flip t₀)) := fun t₀ s ↦ by
    dsimp only [par]; rcases Int.emod_two_eq_zero_or_one s with hs | hs
    · simp [hs, show (s + 1) % 2 ≠ 0 by omega]
    · simp [hs, show (s + 1) % 2 = 0 by omega, hflip_inv t₀]
  refine InL0.countable ?_ ?_
  · refine ⟨chk t1100, fun p ↦ Finset.mem_coe.mpr (mem_maskToTileset_10_iff.mpr ?_),
      fun p ↦ ?_, fun p ↦ ?_⟩
    · dsimp only [chk, flip]; cases par (p 0 + p 1) <;> simp [t1100_def, t0011_def]
    · dsimp only [chk]; simp only [vec2_zero_idx, vec2_one_idx, Pi.add_apply]
      rw [show p 0 + 1 + (p 1 + 0) = (p 0 + p 1) + 1 by ring, hchk_step]
      cases par (p 0 + p 1) <;> simp [flip, t1100_def]
    · dsimp only [chk]; simp only [vec2_zero_idx, vec2_one_idx, Pi.add_apply]
      rw [show p 0 + 0 + (p 1 + 1) = (p 0 + p 1) + 1 by ring, hchk_step]
      cases par (p 0 + p 1) <;> simp [flip, t1100_def]
  · refine ((finite_singleton (chk t1100)).union (finite_singleton (chk t0011))).countable.mono
      fun x hx ↦ ?_
    have hmem : ∀ q, x q = t1100 ∨ x q = t0011 := fun q ↦
      mem_maskToTileset_10_iff.mp (Finset.mem_coe.mp (hx.1 q))
    have hflipH : ∀ p : Zd 2, x (p + vec2 1 0) = flip (x p) := fun p ↦ by
      have hm := hx.2.1 p
      rcases hmem p with h | h <;> rcases hmem (p + vec2 1 0) with h1 | h1 <;>
        simp [flip, h, h1, t1100_def, t0011_def] at hm ⊢
    have hflipV : ∀ p : Zd 2, x (p + vec2 0 1) = flip (x p) := fun p ↦ by
      have hm := hx.2.2 p
      rcases hmem p with h | h <;> rcases hmem (p + vec2 0 1) with h1 | h1 <;>
        simp [flip, h, h1, t1100_def, t0011_def] at hm ⊢
    have hchk : ∀ p : Zd 2, x p = chk (x 0) p := zd2_eq_of_steps (f := fun _ ↦ flip)
      (fun _ ↦ hflip_inv) (fun i p ↦ match i with | 0 => hflipH p | 1 => hflipV p)
      (fun i p ↦ match i with
        | 0 => by
          dsimp only [chk, axisVec, coordVec]; simp only [↓reduceIte, Pi.add_apply, vec2_zero_idx,
            vec2_one_idx, show p 0 + 1 + (p 1 + 0) = (p 0 + p 1) + 1 by ring, hchk_step]
        | 1 => by
          dsimp only [chk, axisVec, coordVec]; simp only [one_ne_zero, ↓reduceIte, Pi.add_apply,
            vec2_zero_idx, vec2_one_idx, show p 0 + 0 + (p 1 + 1) = (p 0 + p 1) + 1 by ring,
            hchk_step])
      (by simp [chk, par])
    rcases hmem 0 with h | h <;> [exact Or.inl (funext fun p ↦ (hchk p).trans (by rw [h]));
      exact Or.inr (funext fun p ↦ (hchk p).trans (by rw [h]))]

private theorem mem_symSetAct_rot90_33_iff {t : BicolorTile} :
    t ∈ symSetAct ⟨1, d4Rot90⟩ (maskToTileset 33 : Set BicolorTile) ↔ t = t0000 ∨ t = t0101 := by
  rw [← coe_symFinsetAct, Finset.mem_coe]
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide

/-- Orbit `97` (`{t0000, t1010, t0101}`) belongs to `L^0_2` as the union of orbit `33` and its
90-degree rotation. -/
theorem inL0_maskToTileset_97 : InL0 2 (wangSubshift (maskToTileset 97 : Set BicolorTile)) := by
  let g : SymGroup := ⟨1, d4Rot90⟩
  let T₁ : Set BicolorTile := (maskToTileset 33 : Set BicolorTile)
  let T₂ : Set BicolorTile := symSetAct g T₁
  have heq : wangSubshift (maskToTileset 97 : Set BicolorTile) =
      wangSubshift T₁ ⊔ wangSubshift T₂ := by
    ext x; simp only [Subshift.mem_sup, mem_wangSubshift_iff, isValidWangConfig_iff, Finset.mem_coe,
      mem_maskToTileset_97_iff, T₁, mem_maskToTileset_33_iff]
    have hT₂ : ∀ t, t ∈ T₂ ↔ t = t0000 ∨ t = t0101 := fun t ↦ mem_symSetAct_rot90_33_iff
    simp only [hT₂]; refine ⟨fun ⟨hxT, hxH, hxV⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hprop : ∀ (v : Zd 2) (t₀ : BicolorTile),
          (t₀ = t1010 ∧ v = vec2 1 0 ∨ t₀ = t0101 ∧ v = vec2 0 1) →
          ∀ q, x q = t₀ → ∀ k : ℤ, x (q + k • v) = t₀ := fun v t₀ ht₀ q hq ↦
        int_propag_iff (by simpa using hq) (fun k ↦ by
          have hq0 := hxT (q + k • v); have hq1 := hxT (q + (k + 1) • v)
          rw [show q + (k + 1) • v = (q + k • v) + v by rw [add_zsmul, one_zsmul, add_assoc]]
            at hq1 ⊢
          rcases ht₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hh := hxH (q + k • vec2 1 0)
            exact ⟨fun hk ↦ by
                rw [hk, t1010_def] at hh
                rcases hq1 with h | h | h <;> simp [h, t0000_def, t1010_def, t0101_def] at hh ⊢,
              fun hk1 ↦ by
                rw [hk1, t1010_def] at hh
                rcases hq0 with h | h | h <;> simp [h, t0000_def, t1010_def, t0101_def] at hh ⊢⟩
          · have hh := hxV (q + k • vec2 0 1)
            exact ⟨fun hk ↦ by
                rw [hk, t0101_def] at hh
                rcases hq1 with h | h | h <;> simp [h, t0000_def, t1010_def, t0101_def] at hh ⊢,
              fun hk1 ↦ by
                rw [hk1, t0101_def] at hh
                rcases hq0 with h | h | h <;> simp [h, t0000_def, t1010_def, t0101_def] at hh ⊢⟩)
      by_cases h0101 : ∃ q : Zd 2, x q = t0101
      · obtain ⟨q, hq⟩ := h0101
        have hcol := hprop (vec2 0 1) t0101 (Or.inr ⟨rfl, rfl⟩) q hq
        refine Or.inr ⟨fun p ↦ ?_, hxH, hxV⟩
        rcases hxT p with hp | hp | hp
        · exact Or.inl hp
        · exfalso
          have hrow := hprop (vec2 1 0) t1010 (Or.inl ⟨rfl, rfl⟩) p hp
          have hpt : p + (q 0 - p 0) • vec2 1 0 = q + (p 1 - q 1) • vec2 0 1 := by
            ext i; fin_cases i <;> simp
          have hmeet := (hrow (q 0 - p 0)).symm.trans ((congrArg x hpt).trans (hcol (p 1 - q 1)))
          simp [t1010_def, t0101_def] at hmeet
        · exact Or.inr hp
      · push Not at h0101; refine Or.inl ⟨fun p ↦ ?_, hxH, hxV⟩
        rcases hxT p with hp | hp | hp
        · exact Or.inl hp
        · exact Or.inr hp
        · exact (h0101 p hp).elim
    · rcases h with ⟨hxT, hxH, hxV⟩ | ⟨hxT, hxH, hxV⟩ <;>
        [exact ⟨fun p ↦ (hxT p).imp id Or.inl, hxH, hxV⟩;
         exact ⟨fun p ↦ (hxT p).imp id Or.inr, hxH, hxV⟩]
  rw [heq]; exact InL0.union inL0_maskToTileset_33
    (inL0_maskToTileset_33.of_isSubshiftWeaklyConjugate
      (wangSubshift_weaklyConjugate_symAction g T₁))

/-- Orbit `98` (`{t1100, t1010, t0101}`) belongs to `L^0_2` (countable subshift of uniform and
anti-diagonal step configurations). -/
theorem inL0_maskToTileset_98 : InL0 2 (wangSubshift (maskToTileset 98 : Set BicolorTile)) := by
  let diagCfg : ℤ → Zd 2 → BicolorTile := fun c p ↦
    if p 0 + p 1 < c then t1010 else if p 0 + p 1 = c then t1100 else t0101
  refine InL0.countable ⟨fun _ ↦ t1010,
      fun _ ↦ Finset.mem_coe.mpr (mem_maskToTileset_98_iff.mpr (Or.inr (Or.inl rfl))),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    ((((finite_singleton (fun _ : Zd 2 ↦ t1010)).union
      (finite_singleton (fun _ : Zd 2 ↦ t0101))).countable.union
      (countable_range diagCfg)).mono fun x hx ↦ ?_)
  have hmem : ∀ q : Zd 2, x q = t1100 ∨ x q = t1010 ∨ x q = t0101 := fun q ↦
    mem_maskToTileset_98_iff.mp (Finset.mem_coe.mp (hx.1 q))
  have hLD : ∀ p : Zd 2, x p = t1100 →
      x (p - vec2 1 0) = t1010 ∧ x (p - vec2 0 1) = t1010 := fun p hp ↦ by
    have hmH := hx.2.1 (p - vec2 1 0); have hmV := hx.2.2 (p - vec2 0 1)
    rw [sub_add_cancel, hp, t1100_def] at hmH hmV
    exact ⟨by rcases hmem (p - vec2 1 0) with h | h | h <;>
        simp [h, t1100_def, t1010_def, t0101_def] at hmH ⊢,
      by rcases hmem (p - vec2 0 1) with h | h | h <;>
        simp [h, t1100_def, t1010_def, t0101_def] at hmV ⊢⟩
  have hRU : ∀ p : Zd 2, x p = t1100 →
      x (p + vec2 1 0) = t0101 ∧ x (p + vec2 0 1) = t0101 := fun p hp ↦ by
    have hmH := hx.2.1 p; have hmV := hx.2.2 p; rw [hp, t1100_def] at hmH hmV
    exact ⟨by rcases hmem (p + vec2 1 0) with h | h | h <;>
        simp [h, t1100_def, t1010_def, t0101_def] at hmH ⊢,
      by rcases hmem (p + vec2 0 1) with h | h | h <;>
        simp [h, t1100_def, t1010_def, t0101_def] at hmV ⊢⟩
  by_cases hex : ∃ p₀ : Zd 2, x p₀ = t1100
  · obtain ⟨p₀, hp₀⟩ := hex; let c : ℤ := p₀ 0 + p₀ 1
    have hdiag_step : ∀ p : Zd 2, x p = t1100 ↔ x (p + vec2 1 (-1)) = t1100 := fun p ↦ by
      have hL : (p + vec2 1 (-1)) - vec2 1 0 = p - vec2 0 1 := by
        (ext i; fin_cases i <;> simp); ring
      have hU : (p + vec2 1 (-1)) + vec2 0 1 = p + vec2 1 0 := by ext i; fin_cases i <;> simp
      refine ⟨fun hp ↦ ?_, fun hq ↦ ?_⟩
      · have hmH := hx.2.1 ((p + vec2 1 (-1)) - vec2 1 0); have hmV := hx.2.2 (p + vec2 1 (-1))
        rw [sub_add_cancel, hL, (hLD p hp).2, t1010_def] at hmH
        rw [hU, (hRU p hp).1, t0101_def] at hmV
        rcases hmem (p + vec2 1 (-1)) with h | h | h <;>
          simp [h, t1100_def, t1010_def, t0101_def] at hmH hmV ⊢
      · have hmH := hx.2.1 p; have hmV := hx.2.2 (p - vec2 0 1); rw [sub_add_cancel] at hmV
        rw [← hU, (hRU _ hq).2, t0101_def] at hmH; rw [← hL, (hLD _ hq).1, t1010_def] at hmV
        rcases hmem p with h | h | h <;> simp [h, t1100_def, t1010_def, t0101_def] at hmH hmV ⊢
    refine Or.inr ⟨c, funext fun p ↦ ?_⟩
    have hbase : x (vec2 (p 0) (c - p 0)) = t1100 := by
      rw [show vec2 (p 0) (c - p 0) = p₀ + (p 0 - p₀ 0) • vec2 1 (-1) by
        (ext i; fin_cases i <;> simp [c]); ring]
      exact int_propag_iff (P := fun k ↦ x (p₀ + k • vec2 1 (-1)) = t1100)
        (by simpa using hp₀) (fun k ↦ by
          rw [show p₀ + (k + 1) • vec2 1 (-1) = (p₀ + k • vec2 1 (-1)) + vec2 1 (-1) by
            rw [add_zsmul, one_zsmul, add_assoc]]; exact hdiag_step _) (p 0 - p₀ 0)
    dsimp only [diagCfg]; split_ifs with hlt heq
    · let n : ℕ := (c - (p 0 + p 1) - 1).toNat
      have hn : (n : ℤ) = c - (p 0 + p 1) - 1 := Int.toNat_of_nonneg (by omega)
      have h1 := (hLD (vec2 (p 0) (c - p 0)) hbase).2; rw [← vec2_sub, sub_zero] at h1
      have hprop := nat_propag_step (P := fun j ↦ x (vec2 (p 0) j) = t1010) (c - p 0 - 1) (-1) h1
        (fun j hj ↦ by
          have hm := hx.2.2 (vec2 (p 0) (j + (-1)))
          rw [← vec2_add, add_zero, show j + (-1) + 1 = j by ring, hj, t1010_def] at hm
          rcases hmem (vec2 (p 0) (j + (-1))) with h | h | h <;>
            simp [h, t1100_def, t1010_def, t0101_def] at hm ⊢) n
      rw [show c - p 0 - 1 + (n : ℤ) * (-1) = p 1 by omega, eta_vec2] at hprop; exact hprop.symm
    · rw [show c - p 0 = p 1 by omega, eta_vec2] at hbase; exact hbase.symm
    · let n : ℕ := (p 0 + p 1 - c - 1).toNat
      have hn : (n : ℤ) = p 0 + p 1 - c - 1 := Int.toNat_of_nonneg (by omega)
      have h1 := (hRU (vec2 (p 0) (c - p 0)) hbase).2; rw [← vec2_add, add_zero] at h1
      have hprop := nat_propag_step (P := fun j ↦ x (vec2 (p 0) j) = t0101) (c - p 0 + 1) 1 h1
        (fun j hj ↦ by
          have hm := hx.2.2 (vec2 (p 0) j); rw [hj, t0101_def, ← vec2_add, add_zero] at hm
          rcases hmem (vec2 (p 0) (j + 1)) with h | h | h <;>
            simp [h, t1100_def, t1010_def, t0101_def] at hm ⊢) n
      rw [show c - p 0 + 1 + (n : ℤ) * 1 = p 1 by omega, eta_vec2] at hprop; exact hprop.symm
  · push Not at hex
    refine Or.inl (wangSubshift_96_subset ⟨fun p ↦ Finset.mem_coe.mpr
      (mem_maskToTileset_96_iff.mpr ?_), hx.2.1, hx.2.2⟩)
    rcases hmem p with h | h | h <;> [exact (hex p h).elim; exact Or.inl h; exact Or.inr h]

/-- Orbit `11` (`{t0000, t1100, t0011}`) belongs to `L^0_2` as a factor of the `(1, 1)`-periodic
shift via horizontal `11`-removal followed by left-edge coloring. -/
theorem inL0_maskToTileset_11 : InL0 2 (wangSubshift (maskToTileset 11 : Set BicolorTile)) := by
  let clean : (Zd 2 → Bool) → Zd 2 → Bool := fun y p ↦ !(y (p - vec2 1 0)) && y p
  let f : (Zd 2 → Bool) → (Zd 2 → BicolorTile) := fun y p ↦
    ⟨clean y p, clean y p, clean y (p + vec2 1 0), clean y (p + vec2 1 0)⟩
  refine inL0_of_zdFactor (InL0.periodic Bool (AddSubgroup.zmultiples (vec2 1 1))) f
    (continuous_pi fun p ↦ ?_) (fun y hy ↦ ?_) (fun g y ↦ funext fun p ↦ ?_) (fun x hx ↦ ?_)
  · dsimp only [f, clean]; simp only [add_sub_cancel_right]
    change Continuous ((fun t : Bool × Bool × Bool ↦
      (⟨!(t.1) && t.2.1, !(t.1) && t.2.1, !(t.2.1) && t.2.2, !(t.2.1) && t.2.2⟩ :
        BicolorTile)) ∘ fun y : Zd 2 → Bool ↦ (y (p - vec2 1 0), y p, y (p + vec2 1 0)))
    exact continuous_of_discreteTopology.comp
      ((continuous_apply _).prodMk ((continuous_apply _).prodMk (continuous_apply _)))
  · have hper : ∀ p : Zd 2, clean y (p + vec2 1 1) = clean y p := fun p ↦ by
      dsimp only [clean]
      rw [show (p + vec2 1 1) - vec2 1 0 = (p - vec2 1 0) + vec2 1 1 by abel,
        periodicSubshift_zmultiples_step hy (p - vec2 1 0), periodicSubshift_zmultiples_step hy p]
    refine ⟨fun p ↦ Finset.mem_coe.mpr (mem_maskToTileset_11_iff.mpr ?_),
      fun _ ↦ rfl, fun p ↦ ?_⟩
    · dsimp only [f, clean]
      cases _ : y (p - vec2 1 0) <;> cases _ : y p <;> cases _ : y (p + vec2 1 0) <;>
        simp_all [t0000_def, t1100_def, t0011_def]
    · dsimp only [f]
      rw [show (p + vec2 0 1) + vec2 1 0 = p + vec2 1 1 by ext i; fin_cases i <;> simp, hper p]
  · dsimp only [f, clean, shift_apply]; congr 2 <;> abel
  · let y : Zd 2 → Bool := fun p ↦ (x p).left
    have hy : y ∈ periodicSubshift Bool (AddSubgroup.zmultiples (vec2 1 1)) :=
      mem_periodicSubshift_zmultiples_of_step fun p ↦ by
        have hmV := hx.2.2 p; have hmH := hx.2.1 (p + vec2 0 1)
        rw [show (p + vec2 0 1) + vec2 1 0 = p + vec2 1 1 by ext i; fin_cases i <;> simp] at hmH
        dsimp only [y]
        rcases mem_maskToTileset_11_iff.mp (Finset.mem_coe.mp (hx.1 p)) with h | h | h <;>
          rcases mem_maskToTileset_11_iff.mp (Finset.mem_coe.mp (hx.1 (p + vec2 0 1))) with
            h1 | h1 | h1 <;> simp only [h, h1, t0000_def, t1100_def, t0011_def] at hmV hmH ⊢ <;>
          first | contradiction | exact hmH.symm
    have hclean : ∀ p : Zd 2, clean y p = y p := fun p ↦ by
      have hm := hx.2.1 (p - vec2 1 0); rw [sub_add_cancel] at hm; dsimp only [clean, y]
      rcases mem_maskToTileset_11_iff.mp (Finset.mem_coe.mp (hx.1 (p - vec2 1 0))) with
        h | h | h <;> simp only [h, t0000_def, t1100_def, t0011_def] at hm ⊢ <;>
        first | rfl | exact hm
    refine ⟨y, hy, funext fun p ↦ ?_⟩
    dsimp only [f]; rw [hclean p, hclean (p + vec2 1 0)]; have hm := hx.2.1 p
    rcases mem_maskToTileset_11_iff.mp (Finset.mem_coe.mp (hx.1 p)) with h | h | h <;>
      simp only [y, h, t0000_def, t1100_def, t0011_def, WangTile.mk.injEq, and_self,
        true_and] at hm ⊢ <;> exact hm.symm

/-- Orbit `225` (`{t0000, t1010, t0101, t1111}`) belongs to `L^0_2` as a factor of the product of
the `(1, 0)`-periodic and `(0, 1)`-periodic shifts. -/
theorem inL0_maskToTileset_225 : InL0 2 (wangSubshift (maskToTileset 225 : Set BicolorTile)) := by
  let f : (Zd 2 → Bool × Bool) → (Zd 2 → BicolorTile) :=
    fun z p ↦ ⟨(z p).1, (z p).2, (z p).1, (z p).2⟩
  refine inL0_of_zdFactor ((InL0.periodic Bool (AddSubgroup.zmultiples (vec2 1 0))).prod
    (InL0.periodic Bool (AddSubgroup.zmultiples (vec2 0 1)))) f
    (continuous_pi fun p ↦ (continuous_of_discreteTopology (f := fun ab : Bool × Bool ↦
      (⟨ab.1, ab.2, ab.1, ab.2⟩ : BicolorTile))).comp (continuous_apply p))
    (fun z hz ↦ ⟨fun p ↦ Finset.mem_coe.mpr (mem_maskToTileset_225_iff.mpr (by
        dsimp only [f]
        cases (z p).1 <;> cases (z p).2 <;> simp [t0000_def, t1010_def, t0101_def, t1111_def])),
      fun p ↦ (periodicSubshift_zmultiples_step hz.1 p).symm,
      fun p ↦ (periodicSubshift_zmultiples_step hz.2 p).symm⟩)
    (fun _ _ ↦ rfl) (fun x hx ↦ ?_)
  refine ⟨fun p ↦ ((x p).left, (x p).top), ⟨mem_periodicSubshift_zmultiples_of_step fun p ↦ ?_,
    mem_periodicSubshift_zmultiples_of_step fun p ↦ ?_⟩, funext fun p ↦ ?_⟩
  · have hm := hx.2.1 p
    rcases mem_maskToTileset_225_iff.mp (Finset.mem_coe.mp (hx.1 p)) with h | h | h | h <;>
      simp only [h, t0000_def, t1010_def, t0101_def, t1111_def] at hm ⊢ <;> exact hm.symm
  · have hm := hx.2.2 p
    rcases mem_maskToTileset_225_iff.mp (Finset.mem_coe.mp (hx.1 (p + vec2 0 1))) with
      h | h | h | h <;> simp only [h, t0000_def, t1010_def, t0101_def, t1111_def] at hm ⊢ <;>
      exact hm.symm
  · rcases mem_maskToTileset_225_iff.mp (Finset.mem_coe.mp (hx.1 p)) with h | h | h | h <;>
      simp [f, h, t0000_def, t1010_def, t0101_def, t1111_def]

/-- Orbit `106` (`{t1100, t0011, t1010, t0101}`) belongs to `L^0_2` as a factor of the
`(1, -1)`-periodic shift. -/
theorem inL0_maskToTileset_106 : InL0 2 (wangSubshift (maskToTileset 106 : Set BicolorTile)) := by
  let f : (Zd 2 → Bool) → (Zd 2 → BicolorTile) :=
    fun z p ↦ ⟨z p, !(z (p + vec2 1 0)), z (p + vec2 1 0), !(z p)⟩
  refine inL0_of_zdFactor (InL0.periodic Bool (AddSubgroup.zmultiples (vec2 1 (-1)))) f
    (continuous_pi fun p ↦ ?_)
    (fun z hz ↦ ⟨fun p ↦ Finset.mem_coe.mpr (mem_maskToTileset_106_iff.mpr (by
        dsimp only [f]; cases _ : z p <;> cases _ : z (p + vec2 1 0) <;>
          simp [t1100_def, t0011_def, t1010_def, t0101_def])),
      fun _ ↦ rfl, fun p ↦ by
        dsimp only [f]; have hstep := periodicSubshift_zmultiples_step hz (p + vec2 0 1)
        have hvec : (p + vec2 0 1) + vec2 1 (-1) = p + vec2 1 0 := by ext i; fin_cases i <;> simp
        rw [hvec] at hstep; exact congrArg (fun b ↦ !b) hstep⟩)
    (fun g z ↦ funext fun p ↦ by dsimp only [f, shift_apply]; rw [add_assoc]) (fun x hx ↦ ?_)
  · change Continuous ((fun ab : Bool × Bool ↦
      (⟨ab.1, !(ab.2), ab.2, !(ab.1)⟩ : BicolorTile)) ∘ fun z : Zd 2 → Bool ↦
      (z p, z (p + vec2 1 0)))
    exact continuous_of_discreteTopology.comp
      ((continuous_apply p).prodMk (continuous_apply (p + vec2 1 0)))
  let z : Zd 2 → Bool := fun p ↦ (x p).left
  have hz : z ∈ periodicSubshift Bool (AddSubgroup.zmultiples (vec2 1 (-1))) :=
    mem_periodicSubshift_zmultiples_of_step fun p ↦ by
      have hmV0 := hx.2.2 (p - vec2 0 1); rw [sub_add_cancel] at hmV0
      have hmH0 := hx.2.1 (p - vec2 0 1)
      have hvec : (p - vec2 0 1) + vec2 1 0 = p + vec2 1 (-1) := by
        (ext i; fin_cases i <;> simp); ring
      rw [hvec] at hmH0; dsimp only [z]
      rcases mem_maskToTileset_106_iff.mp (Finset.mem_coe.mp (hx.1 p)) with h | h | h | h <;>
        rcases mem_maskToTileset_106_iff.mp (Finset.mem_coe.mp (hx.1 (p - vec2 0 1))) with
          h1 | h1 | h1 | h1 <;>
        simp only [h, h1, t1100_def, t0011_def, t1010_def, t0101_def,
          Bool.true_eq_false, Bool.false_eq_true] at hmV0 hmH0 ⊢ <;> exact hmH0.symm
  refine ⟨z, hz, funext fun p ↦ ?_⟩; have hm := hx.2.1 p
  rcases mem_maskToTileset_106_iff.mp (Finset.mem_coe.mp (hx.1 p)) with h | h | h | h <;>
    simp only [f, z, h, t1100_def, t0011_def, t1010_def, t0101_def, Bool.not_true,
      Bool.not_false, WangTile.mk.injEq, and_true, true_and] at hm ⊢ <;>
    exact ⟨congrArg (fun b ↦ !b) hm.symm, hm.symm⟩

private def antiAxisSubshift (i : Fin 2) : Subshift Bool (Zd 2) where
  carrier := {a : Zd 2 → Bool | ∀ p : Zd 2, a (p + axisVec i) = !(a p)}
  isClosed := by
    simpa [Set.ofPred_forall] using isClosed_iInter fun p ↦ isClosed_eq
      (continuous_apply (p + axisVec i))
      ((continuous_of_discreteTopology (f := fun b : Bool ↦ !b)).comp (continuous_apply p))
  mapsTo g a ha p := by simp only [shift_apply, ← add_assoc]; exact ha (g + p)

private def checkerAxisSubshift (i : Fin 2) : Subshift Bool (Zd 2) where
  carrier := {c : Zd 2 → Bool |
    ∀ p : Zd 2, c (p + axisVec i) = !(c p) ∧ c (p + axisVec i.rev) = c p}
  isClosed := by
    simpa [Set.ofPred_forall, Set.ofPred_and] using isClosed_iInter fun p ↦
      (isClosed_eq (continuous_apply (p + axisVec i))
        ((continuous_of_discreteTopology (f := fun b : Bool ↦ !b)).comp (continuous_apply p))).inter
        (isClosed_eq (continuous_apply (p + axisVec i.rev)) (continuous_apply p))
  mapsTo g c hc p := by simp only [shift_apply, ← add_assoc]; exact hc (g + p)

private theorem inL0_checkerAxisSubshift (i : Fin 2) : InL0 2 (checkerAxisSubshift i) := by
  let pat : Bool → Zd 2 → Bool := fun b₀ p ↦ if p i % 2 = 0 then b₀ else !b₀
  have hstep_pat : ∀ (b₀ : Bool) (s : ℤ),
      (if (s + 1) % 2 = 0 then b₀ else !b₀) = !(if s % 2 = 0 then b₀ else !b₀) := fun b₀ s ↦ by
    rcases Int.emod_two_eq_zero_or_one s with hs | hs
    · simp [hs, show (s + 1) % 2 ≠ 0 by omega]
    · simp [hs, show (s + 1) % 2 = 0 by omega]
  have hpat : ∀ b₀ : Bool, pat b₀ ∈ checkerAxisSubshift i := fun b₀ p ↦ by
    dsimp only [pat, axisVec, coordVec]; fin_cases i <;> simp [hstep_pat]
  refine InL0.countable ⟨pat true, hpat true⟩
    (((finite_singleton (pat true)).union (finite_singleton (pat false))).countable.mono
      fun c hc ↦ ?_)
  have hconst : ∀ p : Zd 2, c p = pat (c 0) p :=
    zd2_eq_of_steps (f := fun j b ↦ if j = i then !b else b) (fun j b ↦ by split_ifs <;> simp)
      (fun j p ↦ by fin_cases i <;> fin_cases j <;> first | exact (hc p).1 | exact (hc p).2)
      (fun j p ↦ by fin_cases i <;> fin_cases j <;>
        first | exact (hpat (c 0) p).1 | exact (hpat (c 0) p).2) (by simp [pat])
  cases h0 : c 0 <;> [exact Or.inr (funext fun p ↦ (hconst p).trans (by rw [h0]));
    exact Or.inl (funext fun p ↦ (hconst p).trans (by rw [h0]))]

private theorem inL0_antiAxisSubshift (i : Fin 2) : InL0 2 (antiAxisSubshift i) := by
  refine inL0_of_zdFactor
    ((InL0.periodic Bool (AddSubgroup.zmultiples (axisVec i))).prod (inL0_checkerAxisSubshift i))
    (fun z p ↦ Bool.xor (z p).1 (z p).2)
    (continuous_pi fun p ↦ (continuous_of_discreteTopology (f := fun ab : Bool × Bool ↦
      Bool.xor ab.1 ab.2)).comp (continuous_apply p))
    (fun z hz p ↦ by
      have h1 : (z (p + axisVec i)).1 = (z p).1 := periodicSubshift_zmultiples_step hz.1 p
      have h2 : (z (p + axisVec i)).2 = !(z p).2 := (hz.2 p).1
      dsimp only; rw [h1, h2]; cases (z p).1 <;> cases (z p).2 <;> rfl)
    (fun _ _ ↦ rfl) (fun a ha ↦ ?_)
  obtain ⟨c₀, hc₀⟩ := (inL0_checkerAxisSubshift i).nonempty
  refine ⟨fun p ↦ (Bool.xor (a p) (c₀ p), c₀ p),
    ⟨mem_periodicSubshift_zmultiples_of_step fun p ↦ ?_, hc₀⟩, funext fun p ↦ ?_⟩
  · dsimp only; rw [ha p, (hc₀ p).1]; cases a p <;> cases c₀ p <;> rfl
  · dsimp only; cases a p <;> cases c₀ p <;> rfl

/-- Orbit `30` (`{t1100, t0110, t0011, t1001}`, the four corner tiles) belongs to `L^0_2`. -/
theorem inL0_maskToTileset_30 : InL0 2 (wangSubshift (maskToTileset 30 : Set BicolorTile)) := by
  let f : (Zd 2 → Bool × Bool) → (Zd 2 → BicolorTile) :=
    fun z p ↦ ⟨(z p).1, (z p).2, !((z p).1), !((z p).2)⟩
  refine inL0_of_zdFactor ((inL0_antiAxisSubshift 0).prod (inL0_antiAxisSubshift 1)) f
    (continuous_pi fun p ↦ (continuous_of_discreteTopology (f := fun ab : Bool × Bool ↦
      (⟨ab.1, ab.2, !ab.1, !ab.2⟩ : BicolorTile))).comp (continuous_apply p))
    (fun z hz ↦ ⟨fun p ↦ Finset.mem_coe.mpr (mem_maskToTileset_30_iff.mpr (by
        dsimp only [f]
        cases (z p).1 <;> cases (z p).2 <;> simp [t1100_def, t0110_def, t0011_def, t1001_def])),
      fun p ↦ by dsimp only [f]; have h1 : (z (p + vec2 1 0)).1 = !(z p).1 := hz.1 p; rw [h1],
      fun p ↦ by
        dsimp only [f]; have h2 : (z (p + vec2 0 1)).2 = !(z p).2 := hz.2 p; rw [h2, Bool.not_not]⟩)
    (fun _ _ ↦ rfl) (fun x hx ↦ ?_)
  refine ⟨fun p ↦ ((x p).left, (x p).top), ⟨fun p ↦ ?_, fun p ↦ ?_⟩, funext fun p ↦ ?_⟩
  · have hm := hx.2.1 p; dsimp only [axisVec, coordVec]; simp only [↓reduceIte]
    rcases mem_maskToTileset_30_iff.mp (Finset.mem_coe.mp (hx.1 p)) with h | h | h | h <;>
      simp only [h, t1100_def, t0110_def, t0011_def, t1001_def] at hm ⊢ <;> exact hm.symm
  · have hm := hx.2.2 p; dsimp only [axisVec, coordVec]; simp only [one_ne_zero, ↓reduceIte]
    rcases mem_maskToTileset_30_iff.mp (Finset.mem_coe.mp (hx.1 (p + vec2 0 1))) with
      h | h | h | h <;> simp only [h, t1100_def, t0110_def, t0011_def, t1001_def] at hm ⊢ <;>
      (cases htop : (x (p + vec2 0 1)).top <;> simp_all)
  · rcases mem_maskToTileset_30_iff.mp (Finset.mem_coe.mp (hx.1 p)) with h | h | h | h <;>
      simp [f, h, t1100_def, t0110_def, t0011_def, t1001_def]

/-! ### The 6 non-minimal `L^0_2` orbits with unused corner tiles -/

private theorem wangSubshift_eq_of_subset {S T : Set BicolorTile} (hST : S ⊆ T)
    (hTS : ∀ {x : Zd 2 → BicolorTile}, IsValidWangConfig T x → ∀ p, x p ∈ S) :
    wangSubshift T = wangSubshift S := by
  ext x; simp only [mem_wangSubshift_iff]
  exact ⟨fun hx ↦ ⟨hTS hx, hx.2.1, hx.2.2⟩, fun hx ↦ ⟨fun p ↦ hST (hx.1 p), hx.2.1, hx.2.2⟩⟩

private theorem wangSubshift_eq_of_bottom_false {m₁ m₂ : ℕ}
    (hsub : (allBicolorTilesList.all fun t ↦
      !(decide (t ∈ maskToTileset m₂)) || decide (t ∈ maskToTileset m₁)) = true)
    (hbot : (allBicolorTilesList.all fun t ↦
      !(decide (t ∈ maskToTileset m₁)) || !(t.bottom)) = true)
    (htop : (allBicolorTilesList.all fun t ↦
      !(decide (t ∈ maskToTileset m₁)) || t.top || decide (t ∈ maskToTileset m₂)) = true) :
    wangSubshift (maskToTileset m₁ : Set BicolorTile) =
      wangSubshift (maskToTileset m₂ : Set BicolorTile) := by
  have hall : ∀ t : BicolorTile, t ∈ allBicolorTilesList := fun t ↦ by
    rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide
  refine wangSubshift_eq_of_subset
    (fun t ht ↦ by
      have h := List.all_eq_true.mp hsub t (hall t)
      simp_all)
    fun {x} hx p ↦ by
      have h1 : (x p) ∈ maskToTileset m₁ := Finset.mem_coe.mp (hx.1 p)
      have h2 : (x (p + vec2 0 1)) ∈ maskToTileset m₁ := Finset.mem_coe.mp (hx.1 (p + vec2 0 1))
      have hb := List.all_eq_true.mp hbot (x (p + vec2 0 1)) (hall _)
      have ht := List.all_eq_true.mp htop (x p) (hall _)
      have hv := hx.2.2 p
      simp_all

private theorem wangSubshift_eq_of_no_t0110 {m₁ m₂ : ℕ}
    (hsub : (allBicolorTilesList.all fun t ↦
      !(decide (t ∈ maskToTileset m₂)) || decide (t ∈ maskToTileset m₁)) = true)
    (hdiff : (allBicolorTilesList.all fun t ↦
      !(decide (t ∈ maskToTileset m₁)) || decide (t = t0110) ||
        decide (t ∈ maskToTileset m₂)) = true)
    (h15 : (allBicolorTilesList.all fun t ↦
      !(decide (t ∈ maskToTileset m₁)) || decide (t ∈ maskToTileset 15)) = true) :
    wangSubshift (maskToTileset m₁ : Set BicolorTile) =
      wangSubshift (maskToTileset m₂ : Set BicolorTile) := by
  have hall : ∀ t : BicolorTile, t ∈ allBicolorTilesList := fun t ↦ by
    rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide
  refine wangSubshift_eq_of_subset
    (fun t ht ↦ by have h := List.all_eq_true.mp hsub t (hall t); simp_all)
    fun {x} hx p ↦ ?_
  have hx15 : ∀ q, x q = t0000 ∨ x q = t1100 ∨ x q = t0110 ∨ x q = t0011 := fun q ↦ by
    have hq1 : x q ∈ maskToTileset m₁ := Finset.mem_coe.mp (hx.1 q)
    have hq2 := List.all_eq_true.mp h15 (x q) (hall _)
    exact mem_maskToTileset_15_iff.mp (by simp_all)
  have hne : x p ≠ t0110 := fun hp ↦ by
    have hv0 := hx.2.2 p; have hh0 := hx.2.1 p
    have hv1 := hx.2.2 (p + vec2 1 0); rw [add_right_comm p _ _] at hv1
    have hh1 := hx.2.1 (p + vec2 0 1)
    rcases hx15 (p + vec2 0 1) with hp01 | hp01 | hp01 | hp01 <;>
      simp [hp, hp01, t0000_def, t1100_def, t0110_def, t0011_def] at hv0
    rcases hx15 (p + vec2 1 0) with hp10 | hp10 | hp10 | hp10 <;>
      simp [hp, hp10, t0000_def, t1100_def, t0110_def, t0011_def] at hh0
    rcases hx15 ((p + vec2 0 1) + vec2 1 0) with hp11 | hp11 | hp11 | hp11 <;>
      simp [hp10, hp11, t0000_def, t1100_def, t0110_def, t0011_def] at hv1
    simp [hp01, hp11, t0011_def] at hh1
  have hp1 : x p ∈ maskToTileset m₁ := Finset.mem_coe.mp (hx.1 p)
  have hd := List.all_eq_true.mp hdiff (x p) (hall _)
  simp_all

/-- Orbit `3` (`{t0000, t1100}`) induces the same Wang subshift as orbit `1` (`{t0000}`). -/
theorem wangSubshift_maskToTileset_3 :
    wangSubshift (maskToTileset 3 : Set BicolorTile) =
      wangSubshift (maskToTileset 1 : Set BicolorTile) := by
  apply wangSubshift_eq_of_bottom_false <;> decide

/-- Orbit `3` belongs to `L^0_2`. -/
theorem inL0_maskToTileset_3 : InL0 2 (wangSubshift (maskToTileset 3 : Set BicolorTile)) :=
  wangSubshift_maskToTileset_3 ▸ inL0_maskToTileset_1

/-- Orbit `35` (`{t0000, t1100, t1010}`) induces the same Wang subshift as orbit `33`. -/
theorem wangSubshift_maskToTileset_35 :
    wangSubshift (maskToTileset 35 : Set BicolorTile) =
      wangSubshift (maskToTileset 33 : Set BicolorTile) := by
  apply wangSubshift_eq_of_bottom_false <;> decide

/-- Orbit `35` belongs to `L^0_2`. -/
theorem inL0_maskToTileset_35 : InL0 2 (wangSubshift (maskToTileset 35 : Set BicolorTile)) :=
  wangSubshift_maskToTileset_35 ▸ inL0_maskToTileset_33

/-- Orbit `7` (`{t0000, t1100, t0110}`) induces the same Wang subshift as orbit `1`. -/
theorem wangSubshift_maskToTileset_7 :
    wangSubshift (maskToTileset 7 : Set BicolorTile) =
      wangSubshift (maskToTileset 1 : Set BicolorTile) := by
  apply wangSubshift_eq_of_bottom_false <;> decide

/-- Orbit `7` belongs to `L^0_2`. -/
theorem inL0_maskToTileset_7 : InL0 2 (wangSubshift (maskToTileset 7 : Set BicolorTile)) :=
  wangSubshift_maskToTileset_7 ▸ inL0_maskToTileset_1

/-- Orbit `39` (`{t0000, t1100, t0110, t1010}`) induces the same Wang subshift as orbit `33`. -/
theorem wangSubshift_maskToTileset_39 :
    wangSubshift (maskToTileset 39 : Set BicolorTile) =
      wangSubshift (maskToTileset 33 : Set BicolorTile) := by
  apply wangSubshift_eq_of_bottom_false <;> decide

/-- Orbit `39` belongs to `L^0_2`. -/
theorem inL0_maskToTileset_39 : InL0 2 (wangSubshift (maskToTileset 39 : Set BicolorTile)) :=
  wangSubshift_maskToTileset_39 ▸ inL0_maskToTileset_33

/-- Orbit `14` (`{t1100, t0110, t0011}`) induces the same Wang subshift as orbit `10`. -/
theorem wangSubshift_maskToTileset_14 :
    wangSubshift (maskToTileset 14 : Set BicolorTile) =
      wangSubshift (maskToTileset 10 : Set BicolorTile) := by
  apply wangSubshift_eq_of_no_t0110 <;> decide

/-- Orbit `14` belongs to `L^0_2`. -/
theorem inL0_maskToTileset_14 : InL0 2 (wangSubshift (maskToTileset 14 : Set BicolorTile)) :=
  wangSubshift_maskToTileset_14 ▸ inL0_maskToTileset_10

/-- Orbit `15` (`{t0000, t1100, t0110, t0011}`) induces the same Wang subshift as orbit `11`. -/
theorem wangSubshift_maskToTileset_15 :
    wangSubshift (maskToTileset 15 : Set BicolorTile) =
      wangSubshift (maskToTileset 11 : Set BicolorTile) := by
  apply wangSubshift_eq_of_no_t0110 <;> decide

/-- Orbit `15` belongs to `L^0_2`. -/
theorem inL0_maskToTileset_15 : InL0 2 (wangSubshift (maskToTileset 15 : Set BicolorTile)) :=
  wangSubshift_maskToTileset_15 ▸ inL0_maskToTileset_11

/-! ### The 2 empty Wang subshift orbits (`m = 2` and `m = 6`) -/

private theorem wangSubshift_eq_empty_of_top_ne_bottom {m : ℕ}
    (hT : (allBicolorTilesList.all fun t ↦
      !(decide (t ∈ maskToTileset m)) || (t.top && !t.bottom)) = true) :
    (wangSubshift (maskToTileset m : Set BicolorTile) : Set (Zd 2 → BicolorTile)) = ∅ := by
  have hall : ∀ t : BicolorTile, t ∈ allBicolorTilesList := fun t ↦ by
    rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide
  ext x; simp only [SetLike.mem_coe, mem_wangSubshift_iff, mem_empty_iff_false, iff_false]
  rintro ⟨hxT, _, hxV⟩; have hv := hxV 0; rw [zero_add] at hv
  have h0 := List.all_eq_true.mp hT (x 0) (hall _)
  have h1 := List.all_eq_true.mp hT (x (vec2 0 1)) (hall _)
  have hx0 : x 0 ∈ maskToTileset m := Finset.mem_coe.mp (hxT 0)
  have hx1 : x (vec2 0 1) ∈ maskToTileset m := Finset.mem_coe.mp (hxT (vec2 0 1))
  simp_all

/-- Orbit `2` (`{t1100}`) induces the empty Wang subshift. -/
theorem wangSubshift_maskToTileset_2_eq_empty :
    (wangSubshift (maskToTileset 2 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) = ∅ := by
  apply wangSubshift_eq_empty_of_top_ne_bottom; decide

/-- Orbit `2` does not belong to `L^0_2`. -/
theorem not_inL0_maskToTileset_2 : ¬ InL0 2 (wangSubshift (maskToTileset 2 : Set BicolorTile)) :=
  fun h ↦ Set.not_nonempty_empty (wangSubshift_maskToTileset_2_eq_empty ▸ h.nonempty)

/-- Orbit `2` does not belong to `L^1`. -/
theorem not_inL1_maskToTileset_2 :
    ¬ InL1 (wangSubshift (maskToTileset 2 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) :=
  fun h ↦ Set.not_nonempty_empty (wangSubshift_maskToTileset_2_eq_empty ▸ h.nonempty)

/-- Orbit `6` (`{t1100, t0110}`) induces the empty Wang subshift. -/
theorem wangSubshift_maskToTileset_6_eq_empty :
    (wangSubshift (maskToTileset 6 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) = ∅ := by
  apply wangSubshift_eq_empty_of_top_ne_bottom; decide

/-- Orbit `6` does not belong to `L^0_2`. -/
theorem not_inL0_maskToTileset_6 : ¬ InL0 2 (wangSubshift (maskToTileset 6 : Set BicolorTile)) :=
  fun h ↦ Set.not_nonempty_empty (wangSubshift_maskToTileset_6_eq_empty ▸ h.nonempty)

/-- Orbit `6` does not belong to `L^1`. -/
theorem not_inL1_maskToTileset_6 :
    ¬ InL1 (wangSubshift (maskToTileset 6 : Set BicolorTile) : Set (Zd 2 → BicolorTile)) :=
  fun h ↦ Set.not_nonempty_empty (wangSubshift_maskToTileset_6_eq_empty ▸ h.nonempty)

end Papers.arxiv_2411_08939
