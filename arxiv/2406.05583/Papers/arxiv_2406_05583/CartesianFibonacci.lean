module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Ismail Ozkaraca, "The Fibonacci
   Space-Filling Curve", arXiv:2406.05583 (v1), https://arxiv.org/abs/2406.05583v1. Original
   paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05583.GoldenGrid

/-!
# The 1D Fibonacci Substitution `μ₁` and Its 2D Cartesian Product `μ₂`

Formalization of Examples `Fibonacci Substitution` (`μ₁`) and `Cartesian Product of Fibonacci
Substitutions` (`μ₂ = μ₁ × μ₁`) from Section 2.1 of `arXiv:2406.05583v1`, including the explicit
product correspondence `FibLabel2 ≃ FibLabel1 × FibLabel1`.

## Main declarations

* `Papers.arxiv_2406_05583.FibLabel1`, `fibLabel1EquivFin`, `fibWidth1`, `fibTile1`, `fibSub1`.
* `Papers.arxiv_2406_05583.FibLabel2`, `fibLabel2EquivFin`, `fibLabel2EquivProd`, `fibWidth2G`,
  `fibHeight2G`, `fibTile2`, `fibPatch2`, `fibSub2`.
* `Papers.arxiv_2406_05583.fibWidth2G_toReal_eq_fibWidth1`,
  `Papers.arxiv_2406_05583.fibHeight2G_toReal_eq_fibWidth1`.

## Source correspondence

* `main.tex` (`arXiv:2406.05583v1`):
  - Example `Fibonacci Substitution` (`main.tex:2340-2342`, Figure
    `Figure_Fibonacci_Substitution`): `FibLabel1`, `fibTile1`, `fibSub1`.
  - Example `Cartesian Product of Fibonacci Substitutions` (`main.tex:2343-2345`, Figure
    `Figure_Fibonacci_times_Fibonacci_Substitution`): `FibLabel2`, `fibLabel2EquivProd`,
    `fibTile2`, `fibPatch2`, `fibSub2`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_05583

open EuclideanGeometry Metric Set
open scoped Pointwise

/-! ### 1. The 1D Fibonacci substitution `μ₁` -/

/-- Labels `A, B` for the 1D Fibonacci substitution `μ₁`. -/
inductive FibLabel1
  | A
  | B
  deriving DecidableEq, Repr

/-- Equivalence `FibLabel1 ≃ Fin 2`. -/
def fibLabel1EquivFin : FibLabel1 ≃ Fin 2 where
  toFun
    | .A => 0
    | .B => 1
  invFun i := if i = 0 then .A else .B
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeFibLabel1 : Fintype FibLabel1 :=
  Fintype.ofEquiv _ fibLabel1EquivFin.symm

/-- Width of a 1D Fibonacci prototile (`φ` for `A`, `1` for `B`). -/
noncomputable def fibWidth1 : FibLabel1 → ℝ
  | .A => Real.goldenRatio
  | .B => 1

@[simp]
theorem fibWidth1_A : fibWidth1 .A = Real.goldenRatio := by rfl

@[simp]
theorem fibWidth1_B : fibWidth1 .B = 1 := by rfl

theorem fibWidth1_pos (c : FibLabel1) : 0 < fibWidth1 c := by
  cases c
  · exact Real.goldenRatio_pos
  · exact zero_lt_one

/-- Base 1D Fibonacci prototile `[0, fibWidth1 c]` with label `c`. -/
noncomputable def fibTile1 (c : FibLabel1) : EuclideanTile 1 FibLabel1 :=
  boxTile (a := vec1 0) (b := vec1 (fibWidth1 c))
    (fun _ ↦ by simpa using fibWidth1_pos c) c

@[simp]
theorem support_fibTile1 (c : FibLabel1) :
    (fibTile1 c).support = boxSet (vec1 0) (vec1 (fibWidth1 c)) := by
  simp [fibTile1]

@[simp]
theorem label_fibTile1 (c : FibLabel1) : (fibTile1 c).label = c := by
  simp [fibTile1]

theorem fibTile1_injective : Function.Injective fibTile1 := by
  intro a b h
  simpa using congrArg EuclideanTile.label h

private lemma fibTile1_B_translate_support :
    ((fibTile1 .B).translate (pt1 Real.goldenRatio)).support =
      boxSet (vec1 Real.goldenRatio) (vec1 (Real.goldenRatio + 1)) := by
  have h0 : ((boxTile (fun _ : Fin 1 ↦ show (0 : ℝ) < 0 + 1 by norm_num) FibLabel1.B).translate
      (pt1 Real.goldenRatio)).support =
      boxSet (vec1 (0 + Real.goldenRatio)) (vec1 (0 + 1 + Real.goldenRatio)) :=
    box1_translate 0 1 Real.goldenRatio zero_lt_one FibLabel1.B
  have heq : boxTile (fun _ : Fin 1 ↦ show (0 : ℝ) < 0 + 1 by norm_num) FibLabel1.B =
      fibTile1 .B := by
    ext p <;> simp [fibTile1, mem_boxSet_iff]
  rw [heq] at h0
  simpa [zero_add, add_comm] using h0

private lemma union_fibPatch1A_support {ts : Finset (EuclideanTile 1 FibLabel1)}
    (hmem : ∀ t, t ∈ ts ↔ t = fibTile1 .A ∨ t = (fibTile1 .B).translate (pt1 Real.goldenRatio)) :
    (⋃ t ∈ ts, t.support) = boxSet (vec1 0) (vec1 (Real.goldenRatio + 1)) := by
  have htB := fibTile1_B_translate_support
  ext x
  simp only [Set.mem_iUnion, hmem]
  constructor
  · rintro ⟨t, rfl | rfl, hx⟩
    · rw [mem_boxSet_iff]
      intro i
      rw [support_fibTile1, mem_boxSet_iff] at hx
      have hxi := hx i
      simp only [vec1_apply, fibWidth1_A, Set.mem_Icc] at hxi ⊢
      exact ⟨hxi.1, by linarith [hxi.2]⟩
    · rw [mem_boxSet_iff]
      intro i
      rw [htB, mem_boxSet_iff] at hx
      have hxi := hx i
      simp only [vec1_apply, Set.mem_Icc] at hxi ⊢
      exact ⟨le_trans Real.goldenRatio_pos.le hxi.1, hxi.2⟩
  · intro hx
    rw [mem_boxSet_iff] at hx
    have hx0 := hx 0
    simp only [vec1_apply, Set.mem_Icc] at hx0
    by_cases hle : x 0 ≤ Real.goldenRatio
    · refine ⟨fibTile1 .A, Or.inl rfl, ?_⟩
      rw [support_fibTile1, mem_boxSet_iff]
      intro i; rw [Subsingleton.elim i 0]
      simp only [vec1_apply, fibWidth1_A, Set.mem_Icc]
      exact ⟨hx0.1, hle⟩
    · refine ⟨(fibTile1 .B).translate (pt1 Real.goldenRatio), Or.inr rfl, ?_⟩
      rw [htB, mem_boxSet_iff]
      intro i; rw [Subsingleton.elim i 0]
      simp only [vec1_apply, Set.mem_Icc]
      exact ⟨(not_le.mp hle).le, hx0.2⟩

private noncomputable def fibPatch1A : TilePatch 1 FibLabel1 :=
  let tA := fibTile1 .A
  let tB := (fibTile1 .B).translate (pt1 Real.goldenRatio)
  let hne : tA ∉ ({tB} : Finset (EuclideanTile 1 FibLabel1)) := by
    rw [Finset.mem_singleton]
    intro heq
    have := congrArg EuclideanTile.label heq
    simp [tA, tB] at this
  let ts : Finset (EuclideanTile 1 FibLabel1) := Finset.cons tA {tB} hne
  have hmem : ∀ t, t ∈ ts ↔ t = tA ∨ t = tB := by intro t; simp [ts]
  have hunion := union_fibPatch1A_support hmem
  have htB := fibTile1_B_translate_support
  ⟨ts,
   by
     rw [hunion]
     exact TauCeti.nonempty_homeomorph_closedBall_of_convex (convex_boxSet _ _)
       (isCompact_boxSet _ _)
       (interior_boxSet_nonempty fun _ ↦ by simpa using by linarith [Real.goldenRatio_pos]) rfl,
   by
     have hd : Disjoint (interior tA.support) (interior tB.support) := by
       rw [show tA = fibTile1 .A from rfl, support_fibTile1,
         show tB = (fibTile1 .B).translate (pt1 Real.goldenRatio) from rfl,
         htB, interior_boxSet, interior_boxSet, Set.disjoint_left]
       intro x hx₁ hx₂
       have h1 := hx₁ 0; have h2 := hx₂ 0
       simp only [vec1_apply, fibWidth1_A, Set.mem_Ioo] at h1 h2
       linarith
     intro a ha b hb hab
     rw [Finset.mem_coe, hmem] at ha hb
     rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
     · exact absurd rfl hab
     · exact hd
     · exact hd.symm
     · exact absurd rfl hab⟩

/-- The 1D Fibonacci substitution `μ₁` (`A ↦ A B`, `B ↦ A`) with expansion factor `φ`. -/
noncomputable def fibSub1 : TileSubstitution 1 FibLabel1 where
  protoset := Finset.univ.map ⟨fibTile1, fibTile1_injective⟩
  label_injOn := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and] at ha hb
    rcases ha with ⟨ca, rfl⟩
    rcases hb with ⟨cb, rfl⟩
    simp only [label_fibTile1] at hab
    rw [hab]
  factor := Real.goldenRatio
  one_lt_factor := Real.one_lt_goldenRatio
  rule t := match t.label with
    | .A => fibPatch1A
    | .B => TilePatch.singleton (fibTile1 .A)
  support_rule p hp := by
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hp
    rcases hp with ⟨c, rfl⟩
    rcases c with _ | _
    · simp only [label_fibTile1, support_fibTile1, fibWidth1_A]
      have hsup : fibPatch1A.support = boxSet (vec1 0) (vec1 (Real.goldenRatio + 1)) := by
        rw [TilePatch.support_def]
        exact union_fibPatch1A_support (by intro t; simp [fibPatch1A])
      rw [hsup]
      ext x
      simp only [mem_boxSet_iff, Set.mem_Icc, Set.mem_smul_set, vec1_apply]
      have hphi := Real.goldenRatio_pos
      have hsq : Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
        simpa only [sq] using Real.goldenRatio_sq
      constructor
      · intro hx
        refine ⟨Real.goldenRatio⁻¹ • x, fun i ↦ ?_, smul_inv_smul₀ hphi.ne' x⟩
        have hxi := hx i
        simp only [PiLp.smul_apply, smul_eq_mul]
        refine ⟨mul_nonneg (inv_nonneg.mpr hphi.le) hxi.1, ?_⟩
        rw [inv_mul_le_iff₀ hphi, hsq]
        exact hxi.2
      · rintro ⟨y, hy, rfl⟩ i
        have hyi := hy i
        simp only [PiLp.smul_apply, smul_eq_mul]
        refine ⟨mul_nonneg hphi.le hyi.1, ?_⟩
        rw [← hsq]
        exact mul_le_mul_of_nonneg_left hyi.2 hphi.le
    · simp only [label_fibTile1, TilePatch.support_singleton, support_fibTile1, fibWidth1_A,
        fibWidth1_B]
      ext x
      simp only [mem_boxSet_iff, Set.mem_Icc, Set.mem_smul_set, vec1_apply]
      have hphi := Real.goldenRatio_pos
      constructor
      · intro hx
        refine ⟨Real.goldenRatio⁻¹ • x, fun i ↦ ?_, smul_inv_smul₀ hphi.ne' x⟩
        have hxi := hx i
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact ⟨mul_nonneg (inv_nonneg.mpr hphi.le) hxi.1, (inv_mul_le_one₀ hphi).mpr hxi.2⟩
      · rintro ⟨y, hy, rfl⟩ i
        have hyi := hy i
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact ⟨mul_nonneg hphi.le hyi.1, by nlinarith [hyi.2]⟩
  tiles_mem p hp t ht := by
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hp
    rcases hp with ⟨c, rfl⟩
    have hmem : ∀ q : FibLabel1, fibTile1 q ∈ Finset.univ.map ⟨fibTile1, fibTile1_injective⟩ :=
      fun q ↦ Finset.mem_map.mpr ⟨q, Finset.mem_univ q, rfl⟩
    cases c
    · simp only [label_fibTile1, fibPatch1A, Finset.mem_cons, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨fibTile1 .A, hmem _, 0, by simp⟩
      · exact ⟨fibTile1 .B, hmem _, pt1 Real.goldenRatio, rfl⟩
    · simp only [label_fibTile1, TilePatch.tiles_singleton, Finset.mem_singleton] at ht
      exact ⟨fibTile1 .A, hmem _, 0, by simp [ht]⟩

@[simp]
theorem mem_fibSub1_protoset_iff (t : EuclideanTile 1 FibLabel1) :
    t ∈ fibSub1.protoset ↔ ∃ c : FibLabel1, fibTile1 c = t := by
  simp [fibSub1]

@[simp]
theorem fibSub1_factor : fibSub1.factor = Real.goldenRatio := by rfl

theorem mem_fibSub1_rule_tiles_iff (s t : EuclideanTile 1 FibLabel1) :
    t ∈ (fibSub1.rule s).tiles ↔ match s.label with
      | .A => t = fibTile1 .A ∨ t = (fibTile1 .B).translate (pt1 Real.goldenRatio)
      | .B => t = fibTile1 .A := by
  cases h : s.label <;> simp [fibSub1, h, fibPatch1A]

/-! ### 2. The 2D Cartesian product substitution `μ₂ = μ₁ × μ₁` -/

/-- Labels `A, B, C, D` for the 2D Cartesian product substitution `μ₂ = μ₁ × μ₁`. -/
inductive FibLabel2
  | A
  | B
  | C
  | D
  deriving DecidableEq, Repr

/-- Equivalence `FibLabel2 ≃ Fin 4`. -/
def fibLabel2EquivFin : FibLabel2 ≃ Fin 4 where
  toFun
    | .A => 0
    | .B => 1
    | .C => 2
    | .D => 3
  invFun i := match i.1 with
    | 0 => .A
    | 1 => .B
    | 2 => .C
    | _ => .D
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeFibLabel2 : Fintype FibLabel2 :=
  Fintype.ofEquiv _ fibLabel2EquivFin.symm

/-- Pairing with 1D labels: `A ↔ (A, A)`, `B ↔ (A, B)`, `C ↔ (B, A)`, `D ↔ (B, B)`. -/
def fibLabel2EquivProd : FibLabel2 ≃ FibLabel1 × FibLabel1 where
  toFun
    | .A => (.A, .A)
    | .B => (.A, .B)
    | .C => (.B, .A)
    | .D => (.B, .B)
  invFun
    | (.A, .A) => .A
    | (.A, .B) => .B
    | (.B, .A) => .C
    | (.B, .B) => .D
  left_inv x := by cases x <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- Exact width in `GoldenCoord` for `FibLabel2`. -/
def fibWidth2G : FibLabel2 → GoldenCoord
  | .A | .B => GoldenCoord.phi
  | .C | .D => 1

/-- Exact height in `GoldenCoord` for `FibLabel2`. -/
def fibHeight2G : FibLabel2 → GoldenCoord
  | .A | .C => GoldenCoord.phi
  | .B | .D => 1

@[simp]
theorem fibWidth2G_A : fibWidth2G .A = GoldenCoord.phi := by rfl

@[simp]
theorem fibWidth2G_B : fibWidth2G .B = GoldenCoord.phi := by rfl

@[simp]
theorem fibWidth2G_C : fibWidth2G .C = 1 := by rfl

@[simp]
theorem fibWidth2G_D : fibWidth2G .D = 1 := by rfl

@[simp]
theorem fibHeight2G_A : fibHeight2G .A = GoldenCoord.phi := by rfl

@[simp]
theorem fibHeight2G_B : fibHeight2G .B = 1 := by rfl

@[simp]
theorem fibHeight2G_C : fibHeight2G .C = GoldenCoord.phi := by rfl

@[simp]
theorem fibHeight2G_D : fibHeight2G .D = 1 := by rfl

theorem fibWidth2_pos (c : FibLabel2) : 0 < (fibWidth2G c).toReal := by
  cases c <;>
    simp only [fibWidth2G_A, fibWidth2G_B, fibWidth2G_C, fibWidth2G_D,
      GoldenCoord.toReal_phi, GoldenCoord.toReal_one] <;>
    first | exact Real.goldenRatio_pos | exact zero_lt_one

theorem fibHeight2_pos (c : FibLabel2) : 0 < (fibHeight2G c).toReal := by
  cases c <;>
    simp only [fibHeight2G_A, fibHeight2G_B, fibHeight2G_C, fibHeight2G_D,
      GoldenCoord.toReal_phi, GoldenCoord.toReal_one] <;>
    first | exact Real.goldenRatio_pos | exact zero_lt_one

theorem fibWidth2G_toReal_eq_fibWidth1 (c : FibLabel2) :
    (fibWidth2G c).toReal = fibWidth1 (fibLabel2EquivProd c).1 := by
  cases c <;> simp [fibLabel2EquivProd]

theorem fibHeight2G_toReal_eq_fibWidth1 (c : FibLabel2) :
    (fibHeight2G c).toReal = fibWidth1 (fibLabel2EquivProd c).2 := by
  cases c <;> simp [fibLabel2EquivProd]

/-- Base 2D rectangle tile `[0, w(c)] × [0, h(c)]` with label `c : FibLabel2`. -/
noncomputable def fibTile2 (c : FibLabel2) : EuclideanTile 2 FibLabel2 :=
  boxTile (a := vec2 0 0) (b := vec2 (fibWidth2G c).toReal (fibHeight2G c).toReal)
    (vec2_lt_vec2 (fibWidth2_pos c) (fibHeight2_pos c)) c

@[simp]
theorem support_fibTile2 (c : FibLabel2) :
    (fibTile2 c).support = boxSet (vec2 0 0) (vec2 (fibWidth2G c).toReal (fibHeight2G c).toReal) :=
  by simp [fibTile2]

@[simp]
theorem label_fibTile2 (c : FibLabel2) : (fibTile2 c).label = c := by
  simp [fibTile2]

theorem fibTile2_injective : Function.Injective fibTile2 := by
  intro a b h
  simpa using congrArg EuclideanTile.label h

theorem fibTile2_translate_support (c : FibLabel2) (sx sy : ℝ) :
    ((fibTile2 c).translate (pt2 sx sy)).support =
      boxSet (vec2 sx sy) (vec2 (sx + (fibWidth2G c).toReal) (sy + (fibHeight2G c).toReal)) := by
  have h0 := box2_translate (x₀ := 0) (y₀ := 0) (fibWidth2_pos c) (fibHeight2_pos c) sx sy c
  have heq : boxTile (vec2_lt_vec2 (by linarith [fibWidth2_pos c] : (0 : ℝ) < 0 +
      (fibWidth2G c).toReal) (by linarith [fibHeight2_pos c] : (0 : ℝ) < 0 +
      (fibHeight2G c).toReal)) c = fibTile2 c := by
    ext p <;> simp [fibTile2]
  rw [heq] at h0
  simpa [zero_add, add_comm] using h0

/-- Target patch of `μ₂` on `c : FibLabel2`. -/
noncomputable def fibPatch2 (c : FibLabel2) : TilePatch 2 FibLabel2 :=
  match c with
  | .A =>
    patch2x2 (fibTile2 .A) ((fibTile2 .B).translate (pt2 0 Real.goldenRatio))
      ((fibTile2 .C).translate (pt2 Real.goldenRatio 0))
      ((fibTile2 .D).translate (pt2 Real.goldenRatio Real.goldenRatio))
      Real.goldenRatio_pos zero_lt_one Real.goldenRatio_pos zero_lt_one
      (by simp)
      (by simpa [add_comm] using fibTile2_translate_support .B 0 Real.goldenRatio)
      (by simpa [add_comm] using fibTile2_translate_support .C Real.goldenRatio 0)
      (by simpa [add_comm] using fibTile2_translate_support .D Real.goldenRatio Real.goldenRatio)
  | .B =>
    patch2x1 (fibTile2 .A) ((fibTile2 .C).translate (pt2 Real.goldenRatio 0))
      Real.goldenRatio_pos zero_lt_one Real.goldenRatio_pos
      (by simp)
      (by simpa [add_comm] using fibTile2_translate_support .C Real.goldenRatio 0)
  | .C =>
    patch1x2 (fibTile2 .A) ((fibTile2 .B).translate (pt2 0 Real.goldenRatio))
      Real.goldenRatio_pos Real.goldenRatio_pos zero_lt_one
      (by simp)
      (by simpa [add_comm] using fibTile2_translate_support .B 0 Real.goldenRatio)
  | .D => TilePatch.singleton (fibTile2 .A)

theorem mem_fibPatch2_tiles_iff (c : FibLabel2) (t : EuclideanTile 2 FibLabel2) :
    t ∈ (fibPatch2 c).tiles ↔ match c with
      | .A => t = fibTile2 .A ∨ t = (fibTile2 .B).translate (pt2 0 Real.goldenRatio) ∨
          t = (fibTile2 .C).translate (pt2 Real.goldenRatio 0) ∨
          t = (fibTile2 .D).translate (pt2 Real.goldenRatio Real.goldenRatio)
      | .B => t = fibTile2 .A ∨ t = (fibTile2 .C).translate (pt2 Real.goldenRatio 0)
      | .C => t = fibTile2 .A ∨ t = (fibTile2 .B).translate (pt2 0 Real.goldenRatio)
      | .D => t = fibTile2 .A := by
  cases c
  · simp [fibPatch2, mem_patch2x2_tiles_iff]
  · simp [fibPatch2, mem_patch2x1_tiles_iff]
  · simp [fibPatch2, mem_patch1x2_tiles_iff]
  · simp [fibPatch2]

theorem support_fibPatch2 (c : FibLabel2) :
    (fibPatch2 c).support =
      boxSet (vec2 0 0)
        (vec2 (Real.goldenRatio * (fibWidth2G c).toReal)
          (Real.goldenRatio * (fibHeight2G c).toReal)) := by
  have hsq : Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
    simpa only [sq] using Real.goldenRatio_sq
  cases c
  · rw [fibPatch2, support_patch2x2]; simp [hsq]
  · rw [fibPatch2, support_patch2x1]; simp [hsq]
  · rw [fibPatch2, support_patch1x2]; simp [hsq]
  · rw [fibPatch2, TilePatch.support_singleton, support_fibTile2]; simp

/-- The 2D Cartesian product of two Fibonacci substitutions `μ₂ = μ₁ × μ₁`. -/
noncomputable def fibSub2 : TileSubstitution 2 FibLabel2 where
  protoset := Finset.univ.map ⟨fibTile2, fibTile2_injective⟩
  label_injOn := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and] at ha hb
    rcases ha with ⟨ca, rfl⟩
    rcases hb with ⟨cb, rfl⟩
    simp only [label_fibTile2] at hab
    rw [hab]
  factor := Real.goldenRatio
  one_lt_factor := Real.one_lt_goldenRatio
  rule t := fibPatch2 t.label
  support_rule p hp := by
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hp
    rcases hp with ⟨c, rfl⟩
    simp only [label_fibTile2, support_fibTile2]
    rw [support_fibPatch2 c, smul_boxSet_zero_two _ _ _ Real.goldenRatio_pos]
  tiles_mem p hp t ht := by
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hp
    rcases hp with ⟨c, rfl⟩
    have hmem : ∀ q : FibLabel2, fibTile2 q ∈ Finset.univ.map ⟨fibTile2, fibTile2_injective⟩ :=
      fun q ↦ Finset.mem_map.mpr ⟨q, Finset.mem_univ q, rfl⟩
    rw [label_fibTile2, mem_fibPatch2_tiles_iff] at ht
    cases c <;> simp only at ht
    · rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨fibTile2 .A, hmem _, 0, by simp⟩
      · exact ⟨fibTile2 .B, hmem _, pt2 0 Real.goldenRatio, rfl⟩
      · exact ⟨fibTile2 .C, hmem _, pt2 Real.goldenRatio 0, rfl⟩
      · exact ⟨fibTile2 .D, hmem _, pt2 Real.goldenRatio Real.goldenRatio, rfl⟩
    · rcases ht with rfl | rfl
      · exact ⟨fibTile2 .A, hmem _, 0, by simp⟩
      · exact ⟨fibTile2 .C, hmem _, pt2 Real.goldenRatio 0, rfl⟩
    · rcases ht with rfl | rfl
      · exact ⟨fibTile2 .A, hmem _, 0, by simp⟩
      · exact ⟨fibTile2 .B, hmem _, pt2 0 Real.goldenRatio, rfl⟩
    · exact ⟨fibTile2 .A, hmem _, 0, by simp [ht]⟩

@[simp]
theorem mem_fibSub2_protoset_iff (t : EuclideanTile 2 FibLabel2) :
    t ∈ fibSub2.protoset ↔ ∃ c : FibLabel2, fibTile2 c = t := by
  simp [fibSub2]

@[simp]
theorem fibSub2_factor : fibSub2.factor = Real.goldenRatio := by rfl

@[simp]
theorem fibSub2_rule (t : EuclideanTile 2 FibLabel2) : fibSub2.rule t = fibPatch2 t.label := by
  rfl

end Papers.arxiv_2406_05583
