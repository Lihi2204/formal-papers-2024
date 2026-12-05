module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan John Gerrard, Kohei Motegi, Kazumitsu
   Sakai, "Higher rank elliptic partition functions and multisymmetric elliptic functions",
   arXiv:2412.13561 (v1), https://arxiv.org/abs/2412.13561, DOI:
   https://doi.org/10.1016/j.nuclphysb.2025.116805. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13561.TransferMatrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Multi-Layer Lattice Partition Functions and Base Freezing Lemmas

Defines the inductive lower-layer partition weight `lowerLayersWeight` and the $M$-layer
$\mathfrak{gl}_{M+1}$ vertex partition functions `multiLayerPsiColor` and `multiLayerPsi`, and
proves top-color restriction (`lowerLayersWeight_castSucc`,
`lowerLayersWeight_succ_eq_multiLayerPsiColor`), Case B rightmost-column freezing
(`multiLayerPsiColor_caseB`), Case A expansion (`multiLayerPsiColor_caseA_sum`), and hook freezing
(`layerGrid_hook_freeze`).
-/

public section

open scoped BigOperators
open EllipticDynamicalRMatrix

namespace Papers.arxiv_2412_13561

section MultiLayer

variable {K : Type*} [CommRing K]

private theorem snoc_add_pi_single_sum_castSucc {N' n : ℕ} (lam : Fin N' → K) (lamTop γ : K)
    (c : Fin n → Fin N') :
    Fin.snoc lam lamTop + ∑ j : Fin n, (Pi.single (c j).castSucc γ : Fin (N' + 1) → K) =
      Fin.snoc (lam + ∑ j : Fin n, (Pi.single (c j) γ : Fin N' → K)) lamTop := by
  ext i; refine Fin.lastCases (by simp) (fun a ↦ ?_) i
  simp [Fin.snoc_castSucc, Finset.sum_apply, Pi.single_apply, Fin.castSucc_inj]

private theorem sum_fin_succ_ne_last {N' k : ℕ} (g : (Fin k → Fin (N' + 1)) → K)
    (hg : ∀ f, (∃ a, f a = Fin.last N') → g f = 0) :
    (∑ f : Fin k → Fin (N' + 1), g f) = ∑ f' : Fin k → Fin N', g (Fin.castSucc ∘ f') := by
  let S := Finset.univ.image fun f' : Fin k → Fin N' ↦ Fin.castSucc ∘ f'
  have hinj : Function.Injective (fun f' : Fin k → Fin N' ↦ Fin.castSucc ∘ f') := fun _ _ h ↦
    funext fun a ↦ Fin.castSucc_injective N' (congrFun h a)
  rw [← Finset.sum_subset (Finset.subset_univ S) ?_, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  intro f _ hf; apply hg; by_contra hno; push Not at hno; apply hf; rw [Finset.mem_image]
  exact ⟨fun a ↦ ⟨(f a).1, Fin.val_lt_last (hno a)⟩, Finset.mem_univ _, funext fun a ↦ by ext; rfl⟩

/-- Weight of the lower `p` layers (`0 .. p - 1`) in a fixed `N`-color vertex model, returning
the contribution where the `k (Fin.last p)` middle columns of layer `p - 1` exit with colors
`bendTop` and the layer immediately above has northwest dynamical parameter `lamNext`. -/
def lowerLayersWeight {N : ℕ}
    (R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (γ : K) :
    ∀ (p : ℕ) (k : Fin (p + 1) → ℕ) (L_I L_II : Fin p → ℕ),
    ((q : Fin p) → Fin (k q.castSucc) → K) → (Fin (k (Fin.last p)) → K) →
    ((q : Fin p) → Fin (L_I q) → K) → ((q : Fin p) → Fin (L_II q) → K) →
    ((q : Fin p) → Fin (L_I q) → Fin N) → ((q : Fin p) → Fin (L_II q) → Fin N) →
    (Fin p → Fin N) → (Fin (k 0) → Fin N) → (Fin N → K) → (Fin (k (Fin.last p)) → Fin N) → K
  | 0, _, _, _, _, _, _, _, _, _, _, leftInit, _, bendTop => if bendTop = leftInit then 1 else 0
  | p' + 1, k, L_I, L_II, x, x_top, y_I, y_II, col_I, col_II, rowCol, leftInit,
      lamNext, bendTop =>
    let lamThis := lamNext + ∑ j : Fin (L_I (Fin.last p')), Pi.single (col_I (Fin.last p') j) γ
    ∑ bendPrev : Fin (k (Fin.last p').castSucc) → Fin N,
      lowerLayersWeight R γ p' (fun q ↦ k q.castSucc) (fun q ↦ L_I q.castSucc)
          (fun q ↦ L_II q.castSucc) (fun q ↦ x q.castSucc) (x (Fin.last p'))
          (fun q ↦ y_I q.castSucc) (fun q ↦ y_II q.castSucc)
          (fun q ↦ col_I q.castSucc) (fun q ↦ col_II q.castSucc)
          (fun q ↦ rowCol q.castSucc) leftInit lamThis bendPrev *
        layerGrid R γ (x (Fin.last p'))
          (mergedVarFin (y_I (Fin.last p')) x_top (y_II (Fin.last p')))
          lamThis bendPrev (fun _ ↦ rowCol (Fin.last p')) (fun _ ↦ rowCol (Fin.last p'))
          (mergedVarFin (col_I (Fin.last p')) bendTop (col_II (Fin.last p')))

@[simp, grind =]
theorem lowerLayersWeight_zero {N : ℕ}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (k : Fin 1 → ℕ) (L_I L_II : Fin 0 → ℕ) (x : (q : Fin 0) → Fin (k q.castSucc) → K)
    (x_top : Fin (k 0) → K) (y_I : (q : Fin 0) → Fin (L_I q) → K)
    (y_II : (q : Fin 0) → Fin (L_II q) → K) (col_I : (q : Fin 0) → Fin (L_I q) → Fin N)
    (col_II : (q : Fin 0) → Fin (L_II q) → Fin N) (rowCol : Fin 0 → Fin N)
    (leftInit : Fin (k 0) → Fin N) (lamNext : Fin N → K) (bendTop : Fin (k 0) → Fin N) :
    lowerLayersWeight R γ 0 k L_I L_II x x_top y_I y_II col_I col_II rowCol leftInit lamNext
      bendTop = if bendTop = leftInit then 1 else 0 := by rw [lowerLayersWeight]

theorem lowerLayersWeight_succ {N p' : ℕ}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (k : Fin (p' + 2) → ℕ) (L_I L_II : Fin (p' + 1) → ℕ)
    (x : (q : Fin (p' + 1)) → Fin (k q.castSucc) → K) (x_top : Fin (k (Fin.last (p' + 1))) → K)
    (y_I : (q : Fin (p' + 1)) → Fin (L_I q) → K) (y_II : (q : Fin (p' + 1)) → Fin (L_II q) → K)
    (col_I : (q : Fin (p' + 1)) → Fin (L_I q) → Fin N)
    (col_II : (q : Fin (p' + 1)) → Fin (L_II q) → Fin N)
    (rowCol : Fin (p' + 1) → Fin N) (leftInit : Fin (k 0) → Fin N)
    (lamNext : Fin N → K) (bendTop : Fin (k (Fin.last (p' + 1))) → Fin N) :
    let lamThis := lamNext + ∑ j : Fin (L_I (Fin.last p')), Pi.single (col_I (Fin.last p') j) γ
    lowerLayersWeight R γ (p' + 1) k L_I L_II x x_top y_I y_II col_I col_II rowCol leftInit
        lamNext bendTop =
      ∑ bendPrev : Fin (k (Fin.last p').castSucc) → Fin N,
        lowerLayersWeight R γ p' (fun q ↦ k q.castSucc) (fun q ↦ L_I q.castSucc)
            (fun q ↦ L_II q.castSucc) (fun q ↦ x q.castSucc) (x (Fin.last p'))
            (fun q ↦ y_I q.castSucc) (fun q ↦ y_II q.castSucc)
            (fun q ↦ col_I q.castSucc) (fun q ↦ col_II q.castSucc)
            (fun q ↦ rowCol q.castSucc) leftInit lamThis bendPrev *
          layerGrid R γ (x (Fin.last p'))
            (mergedVarFin (y_I (Fin.last p')) x_top (y_II (Fin.last p')))
            lamThis bendPrev (fun _ ↦ rowCol (Fin.last p')) (fun _ ↦ rowCol (Fin.last p'))
            (mergedVarFin (col_I (Fin.last p')) bendTop (col_II (Fin.last p'))) := by
  rw [lowerLayersWeight]

private theorem mergedVarFin_comp_castSucc {N L1 K2 L2 : ℕ}
    (a : Fin L1 → Fin N) (b : Fin K2 → Fin N) (c : Fin L2 → Fin N) :
    Fin.castSucc ∘ mergedVarFin a b c =
      mergedVarFin (Fin.castSucc ∘ a) (Fin.castSucc ∘ b) (Fin.castSucc ∘ c) := by
  ext idx; simp only [Function.comp_apply, mergedVarFin_def]; split_ifs <;> rfl

theorem lowerLayersWeight_castSucc {N' : ℕ} (lamTop : K)
    {R : K → K → (Fin (N' + 1) → K) →
      Matrix (Fin (N' + 1) × Fin (N' + 1)) (Fin (N' + 1) × Fin (N' + 1)) K} {γ : K}
    (hIce : IsIceVertex R) :
    ∀ (p : ℕ) (k : Fin (p + 1) → ℕ) (L_I L_II : Fin p → ℕ)
    (x : (q : Fin p) → Fin (k q.castSucc) → K) (x_top : Fin (k (Fin.last p)) → K)
    (y_I : (q : Fin p) → Fin (L_I q) → K) (y_II : (q : Fin p) → Fin (L_II q) → K)
    (col_I : (q : Fin p) → Fin (L_I q) → Fin N')
    (col_II : (q : Fin p) → Fin (L_II q) → Fin N')
    (rowCol : Fin p → Fin N') (leftInit : Fin (k 0) → Fin N') (lamNext : Fin N' → K)
    (bendTop : Fin (k (Fin.last p)) → Fin N'),
    lowerLayersWeight R γ p k L_I L_II x x_top y_I y_II
        (fun q ↦ Fin.castSucc ∘ col_I q) (fun q ↦ Fin.castSucc ∘ col_II q)
        (Fin.castSucc ∘ rowCol) (Fin.castSucc ∘ leftInit) (Fin.snoc lamNext lamTop)
        (Fin.castSucc ∘ bendTop) =
      lowerLayersWeight (restrictR lamTop R) γ p k L_I L_II x x_top y_I y_II col_I col_II
        rowCol leftInit lamNext bendTop
  | 0, _, _, _, _, _, _, _, _, _, _, leftInit, _, bendTop => by
    have hinj : (Fin.castSucc ∘ bendTop = Fin.castSucc ∘ leftInit) ↔ bendTop = leftInit :=
      ⟨fun h ↦ funext fun a ↦ Fin.castSucc_injective N' (congrFun h a), fun h ↦ h ▸ rfl⟩
    simp [lowerLayersWeight_zero, hinj]
  | p' + 1, k, L_I, L_II, x, x_top, y_I, y_II, col_I, col_II, rowCol, leftInit, lamNext,
      bendTop => by
    rw [lowerLayersWeight_succ, lowerLayersWeight_succ, sum_fin_succ_ne_last _ ?_]
    · refine Finset.sum_congr rfl fun bendPrev' _ ↦ ?_
      have hlam := snoc_add_pi_single_sum_castSucc lamNext lamTop γ (col_I (Fin.last p'))
      have ih := lowerLayersWeight_castSucc lamTop (γ := γ) hIce p' (fun q ↦ k q.castSucc)
        (fun q ↦ L_I q.castSucc) (fun q ↦ L_II q.castSucc) (fun q ↦ x q.castSucc)
        (x (Fin.last p')) (fun q ↦ y_I q.castSucc) (fun q ↦ y_II q.castSucc)
        (fun q ↦ col_I q.castSucc) (fun q ↦ col_II q.castSucc) (fun q ↦ rowCol q.castSucc)
        leftInit (lamNext + ∑ j : Fin (L_I (Fin.last p')), Pi.single (col_I (Fin.last p') j) γ)
        bendPrev'
      have hlg := layerGrid_castSucc lamTop (γ := γ) hIce (x (Fin.last p'))
        (mergedVarFin (y_I (Fin.last p')) x_top (y_II (Fin.last p')))
        (lamNext + ∑ j : Fin (L_I (Fin.last p')), Pi.single (col_I (Fin.last p') j) γ)
        bendPrev' (fun _ ↦ rowCol (Fin.last p')) (fun _ ↦ rowCol (Fin.last p'))
        (mergedVarFin (col_I (Fin.last p')) bendTop (col_II (Fin.last p')))
      have hlam' : Fin.snoc lamNext lamTop +
          ∑ j : Fin (L_I (Fin.last p')),
            (Pi.single ((Fin.castSucc ∘ col_I (Fin.last p')) j) γ : Fin (N' + 1) → K) =
          Fin.snoc (α := fun _ ↦ K)
            (lamNext + ∑ j : Fin (L_I (Fin.last p')), Pi.single (col_I (Fin.last p') j) γ)
            lamTop := by
        simpa only [Function.comp_apply] using hlam
      have hrc : (Fin.castSucc ∘ fun q : Fin p' ↦ rowCol q.castSucc) =
          fun q ↦ (Fin.castSucc ∘ rowCol) q.castSucc := rfl
      have hrc_last : (Fin.castSucc ∘ fun _ : Fin (L_I (Fin.last p') + k (Fin.last (p' + 1)) +
          L_II (Fin.last p')) ↦ rowCol (Fin.last p')) =
          fun _ ↦ (Fin.castSucc ∘ rowCol) (Fin.last p') := rfl
      rw [hrc] at ih; rw [mergedVarFin_comp_castSucc, hrc_last] at hlg
      rw [hlam']
      exact congrArg₂ (· * ·) ih hlg
    · rintro bendPrev ⟨a, ha⟩
      have h0 : layerGrid R γ (x (Fin.last p'))
          (mergedVarFin (y_I (Fin.last p')) x_top (y_II (Fin.last p')))
          (Fin.snoc lamNext lamTop + ∑ j : Fin (L_I (Fin.last p')),
            Pi.single ((Fin.castSucc ∘ col_I (Fin.last p')) j) γ)
          bendPrev (fun _ ↦ (Fin.castSucc ∘ rowCol) (Fin.last p'))
          (fun _ ↦ (Fin.castSucc ∘ rowCol) (Fin.last p'))
          (mergedVarFin (Fin.castSucc ∘ col_I (Fin.last p')) (Fin.castSucc ∘ bendTop)
            (Fin.castSucc ∘ col_II (Fin.last p'))) = 0 := by
        by_contra hnz
        refine (layerGrid_ne_last hIce _ _ _ _ _ _ _ (fun _ ↦ ?_) (fun c ↦ ?_) hnz).1 a ha
        · exact (Fin.castSucc_lt_last _).ne
        · rw [← mergedVarFin_comp_castSucc]; exact (Fin.castSucc_lt_last _).ne
      rw [h0, mul_zero]

/-- Multi-layer $\mathfrak{gl}_{m+2}$ vertex partition function parameterized by explicit top,
left, and right color arrays. -/
def multiLayerPsiColor {m : ℕ}
    (R : K → K → (Fin (m + 2) → K) →
      Matrix (Fin (m + 2) × Fin (m + 2)) (Fin (m + 2) × Fin (m + 2)) K)
    (γ : K) (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (col_I : (q : Fin m) → Fin (L_I q) → Fin (m + 2))
    (col_II : (q : Fin m) → Fin (L_II q) → Fin (m + 2))
    (col_top : Fin L_top → Fin (m + 2)) (lam : Fin (m + 2) → K) : K :=
  ∑ bend : Fin (k (Fin.last m)) → Fin (m + 2),
    lowerLayersWeight R γ m k L_I L_II (fun q ↦ x q.castSucc) (x (Fin.last m))
        y_I y_II col_I col_II (fun q ↦ q.succ.castSucc) (fun _ ↦ 0) lam bend *
      layerGrid R γ (x (Fin.last m)) y_top lam bend (fun _ ↦ Fin.last (m + 1))
        (fun _ ↦ Fin.last (m + 1)) col_top

theorem multiLayerPsiColor_def {m : ℕ}
    {R : K → K → (Fin (m + 2) → K) →
      Matrix (Fin (m + 2) × Fin (m + 2)) (Fin (m + 2) × Fin (m + 2)) K} {γ : K}
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (col_I : (q : Fin m) → Fin (L_I q) → Fin (m + 2))
    (col_II : (q : Fin m) → Fin (L_II q) → Fin (m + 2))
    (col_top : Fin L_top → Fin (m + 2)) (lam : Fin (m + 2) → K) :
    multiLayerPsiColor R γ k L_I L_II L_top x y_I y_II y_top col_I col_II col_top lam =
      ∑ bend : Fin (k (Fin.last m)) → Fin (m + 2),
        lowerLayersWeight R γ m k L_I L_II (fun q ↦ x q.castSucc) (x (Fin.last m))
            y_I y_II col_I col_II (fun q ↦ q.succ.castSucc) (fun _ ↦ 0) lam bend *
          layerGrid R γ (x (Fin.last m)) y_top lam bend (fun _ ↦ Fin.last (m + 1))
            (fun _ ↦ Fin.last (m + 1)) col_top := by rfl

@[simp]
theorem multiLayerPsiColor_zero
    {R : K → K → (Fin 2 → K) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K} {γ : K}
    (k : Fin 1 → ℕ) (L_I L_II : Fin 0 → ℕ) (L_top : ℕ)
    (x : (p : Fin 1) → Fin (k p) → K)
    (y_I : (q : Fin 0) → Fin (L_I q) → K) (y_II : (q : Fin 0) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (col_I : (q : Fin 0) → Fin (L_I q) → Fin 2)
    (col_II : (q : Fin 0) → Fin (L_II q) → Fin 2) (col_top : Fin L_top → Fin 2) (lam : Fin 2 → K) :
    multiLayerPsiColor R γ k L_I L_II L_top x y_I y_II y_top col_I col_II col_top lam =
      layerGrid R γ (x 0) y_top lam (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) col_top := by
  rw [multiLayerPsiColor_def]; simp_rw [lowerLayersWeight_zero]
  rw [Finset.sum_eq_single (fun _ ↦ 0)
    (fun b _ hb ↦ by rw [ite_eq_right (fun h ↦ hb (by simpa using h)), zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- Multi-layer $\mathfrak{gl}_{m+2}$ vertex partition function indexed by a Foda--Manabe label
tuple `I : Fin (m + 1) → Finset ℕ`. -/
def multiLayerPsi {m : ℕ}
    (R : K → K → (Fin (m + 2) → K) →
      Matrix (Fin (m + 2) × Fin (m + 2)) (Fin (m + 2) × Fin (m + 2)) K)
    (γ : K) (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → K) : K :=
  multiLayerPsiColor R γ k L_I L_II L_top x y_I y_II y_top
    (fun q j ↦ colorOfLabel L_I L_II L_top I (leftSiteCoord L_I q j))
    (fun q j ↦ colorOfLabel L_I L_II L_top I (rightSiteCoord L_I L_II L_top q j))
    (fun j ↦ colorOfLabel L_I L_II L_top I (topSiteCoord L_I j)) lam

theorem multiLayerPsi_def {m : ℕ}
    {R : K → K → (Fin (m + 2) → K) →
      Matrix (Fin (m + 2) × Fin (m + 2)) (Fin (m + 2) × Fin (m + 2)) K} {γ : K}
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → K) :
    multiLayerPsi R γ k L_I L_II L_top x y_I y_II y_top I lam =
      multiLayerPsiColor R γ k L_I L_II L_top x y_I y_II y_top
        (fun q j ↦ colorOfLabel L_I L_II L_top I (leftSiteCoord L_I q j))
        (fun q j ↦ colorOfLabel L_I L_II L_top I (rightSiteCoord L_I L_II L_top q j))
        (fun j ↦ colorOfLabel L_I L_II L_top I (topSiteCoord L_I j)) lam := by rfl

end MultiLayer

section BaseFreezing

variable {K : Type*} [CommRing K]

/-- Rightmost-column Case B freezing (`col_top (Fin.last L') = Fin.last (m + 1)`). -/
theorem multiLayerPsiColor_caseB {m : ℕ}
    {R : K → K → (Fin (m + 2) → K) →
      Matrix (Fin (m + 2) × Fin (m + 2)) (Fin (m + 2) × Fin (m + 2)) K} {γ : K}
    (hIce : IsIceVertex R) (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin (L' + 1) → K)
    (col_I : (q : Fin m) → Fin (L_I q) → Fin (m + 2))
    (col_II : (q : Fin m) → Fin (L_II q) → Fin (m + 2))
    (col_top : Fin (L' + 1) → Fin (m + 2)) (lam : Fin (m + 2) → K)
    (hc : col_top (Fin.last L') = Fin.last (m + 1)) :
    let M1 := Fin.last (m + 1)
    let Λ := lam - ∑ j : Fin L', Pi.single (col_top j.castSucc) γ
    multiLayerPsiColor R γ k L_I L_II (L' + 1) x y_I y_II y_top col_I col_II col_top lam =
      (∏ a : Fin (k (Fin.last m)),
          R (x (Fin.last m) a) (y_top (Fin.last L')) (Λ - a.1 • Pi.single M1 γ) (M1, M1) (M1, M1)) *
        multiLayerPsiColor R γ k L_I L_II L' x y_I y_II (Fin.init y_top) col_I col_II
          (Fin.init col_top) lam := by
  dsimp only
  rw [multiLayerPsiColor_def, multiLayerPsiColor_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun bend _ ↦ ?_
  rw [layerGrid_snoc, hc]
  simp_rw [singleCol_freeze_same hIce]
  rw [Finset.sum_eq_single (fun _ ↦ Fin.last (m + 1))
    (fun mid _ hne ↦ by rw [ite_eq_right hne, zero_mul, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, one_mul, Fin.init_def]; ring

/-- Rightmost-column Case A expansion (`col_top (Fin.last L') ≠ Fin.last (m + 1)`), isolating all
dependence on `y_top (Fin.last L')` inside `colWeight`. -/
theorem multiLayerPsiColor_caseA_sum {m : ℕ}
    {R : K → K → (Fin (m + 2) → K) →
      Matrix (Fin (m + 2) × Fin (m + 2)) (Fin (m + 2) × Fin (m + 2)) K} {γ : K}
    (hIce : IsIceVertex R) (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin (L' + 1) → K)
    (col_I : (q : Fin m) → Fin (L_I q) → Fin (m + 2))
    (col_II : (q : Fin m) → Fin (L_II q) → Fin (m + 2))
    (col_top : Fin (L' + 1) → Fin (m + 2)) (lam : Fin (m + 2) → K)
    (hc : col_top (Fin.last L') ≠ Fin.last (m + 1)) :
    let M1 := Fin.last (m + 1)
    let c := col_top (Fin.last L')
    let Λ := lam - ∑ j : Fin L', Pi.single (col_top j.castSucc) γ
    multiLayerPsiColor R γ k L_I L_II (L' + 1) x y_I y_II y_top col_I col_II col_top lam =
      ∑ l : Fin (k (Fin.last m)),
        (∑ bend : Fin (k (Fin.last m)) → Fin (m + 2),
          lowerLayersWeight R γ m k L_I L_II (fun q ↦ x q.castSucc) (x (Fin.last m))
              y_I y_II col_I col_II (fun q ↦ q.succ.castSucc) (fun _ ↦ 0) lam bend *
            layerGrid R γ (x (Fin.last m)) (Fin.init y_top) lam bend (fun _ ↦ M1)
              (fun a ↦ if a = l then c else M1) (Fin.init col_top)) *
          colWeight R γ (x (Fin.last m)) (y_top (Fin.last L')) Λ c l := by
  dsimp only
  rw [multiLayerPsiColor_def]
  have hstep : ∀ bend : Fin (k (Fin.last m)) → Fin (m + 2),
      layerGrid R γ (x (Fin.last m)) y_top lam bend (fun _ ↦ Fin.last (m + 1))
        (fun _ ↦ Fin.last (m + 1)) col_top =
      ∑ l : Fin (k (Fin.last m)),
        layerGrid R γ (x (Fin.last m)) (Fin.init y_top) lam bend (fun _ ↦ Fin.last (m + 1))
          (fun a ↦ if a = l then col_top (Fin.last L') else Fin.last (m + 1)) (Fin.init col_top) *
          colWeight R γ (x (Fin.last m)) (y_top (Fin.last L'))
            (lam - ∑ j : Fin L', Pi.single (col_top j.castSucc) γ) (col_top (Fin.last L')) l := by
    intro bend
    rw [layerGrid_snoc]
    simp_rw [singleCol_caseA_eq hIce hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single (fun a ↦ if a = l then col_top (Fin.last L') else Fin.last (m + 1))
      (fun mid _ hne ↦ by rw [ite_eq_right hne, zero_mul, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [Fin.init_def]
  simp_rw [hstep, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

theorem colWeight_last_of_vanish {N' k' : ℕ}
    {R : K → K → (Fin (N' + 1) → K) →
      Matrix (Fin (N' + 1) × Fin (N' + 1)) (Fin (N' + 1) × Fin (N' + 1)) K} {γ : K}
    (z : Fin (k' + 1) → K) (w : K) (Λ : Fin (N' + 1) → K) (c : Fin (N' + 1)) (l : Fin (k' + 1))
    (hVanish : ∀ Λ', R (z (Fin.last k')) w Λ' (Fin.last N', Fin.last N')
      (Fin.last N', Fin.last N') = 0) :
    let M1 := Fin.last N'
    colWeight R γ z w Λ c l =
      if l = Fin.last k' then
        (∏ a : Fin k', R (z a.castSucc) w (Λ - a.1 • Pi.single M1 γ) (M1, c) (M1, c)) *
          R (z (Fin.last k')) w (Λ - k' • Pi.single M1 γ) (M1, c) (c, M1)
      else 0 := by
  dsimp only
  rw [colWeight_def, Fin.prod_univ_castSucc]
  by_cases hl : l = Fin.last k'
  · subst hl
    simp only [↓reduceIte, lt_self_iff_false, Fin.castSucc_lt_last, Fin.val_castSucc, Fin.val_last]
  · have hlt : l < Fin.last k' := lt_of_le_of_ne (Fin.le_last l) hl
    have hnotlt : ¬ Fin.last k' < l := not_lt_of_gt hlt
    rw [ite_eq_right hl, ite_eq_right hnotlt, ite_eq_right (Ne.symm hl), hVanish, mul_zero]

theorem layerGrid_hook_freeze {N' k' L' : ℕ}
    {R : K → K → (Fin (N' + 1) → K) →
      Matrix (Fin (N' + 1) × Fin (N' + 1)) (Fin (N' + 1) × Fin (N' + 1)) K} {γ : K}
    (hIce : IsIceVertex R) {c : Fin (N' + 1)} (hc : c ≠ Fin.last N')
    (z : Fin (k' + 1) → K) (w : Fin L' → K) (lam : Fin (N' + 1) → K)
    (bend : Fin (k' + 1) → Fin (N' + 1)) (topOut : Fin L' → Fin (N' + 1)) :
    let M1 := Fin.last N'
    let Λ := lam - ∑ j : Fin L', Pi.single (topOut j) γ
    layerGrid R γ z w lam bend (fun _ ↦ M1) (fun a ↦ if a = Fin.last k' then c else M1) topOut =
      (if bend (Fin.last k') = c then 1 else 0) *
        (∏ j : Fin L',
          R (z (Fin.last k')) (w j)
            (Λ + ((L' : ℤ) - (k' : ℤ) - (j.1 : ℤ)) • Pi.single M1 γ) (c, M1) (c, M1)) *
        layerGrid R γ (Fin.init z) w lam (Fin.init bend) (fun _ ↦ M1) (fun _ ↦ M1) topOut := by
  dsimp only
  rw [layerGrid_eq_layerGridRow hIce, layerGrid_eq_layerGridRow hIce, layerGridRow_snoc]
  have hout_init : (Fin.init fun a : Fin (k' + 1) ↦ if a = Fin.last k' then c else Fin.last N') =
      fun _ : Fin k' ↦ Fin.last N' :=
    funext fun a ↦ by simp [Fin.init_def, (Fin.castSucc_lt_last a).ne]
  have hout_last :
      (fun a : Fin (k' + 1) ↦ if a = Fin.last k' then c else Fin.last N') (Fin.last k') = c :=
    by simp
  have hsum : (∑ vMid : Fin L' → Fin (N' + 1),
      layerGridRow R γ (Fin.init z) w lam (Fin.init bend) vMid
          (Fin.init fun a ↦ if a = Fin.last k' then c else Fin.last N') topOut *
        singleRow R γ (z (Fin.last k')) w (lam - ∑ a : Fin k', Pi.single (bend a.castSucc) γ)
          (bend (Fin.last k')) (fun _ ↦ Fin.last N')
          ((fun a ↦ if a = Fin.last k' then c else Fin.last N') (Fin.last k')) vMid) =
      ∑ vMid : Fin L' → Fin (N' + 1),
        layerGridRow R γ (Fin.init z) w lam (Fin.init bend) vMid (fun _ ↦ Fin.last N') topOut *
          ((if bend (Fin.last k') = c ∧ vMid = fun _ ↦ Fin.last N' then 1 else 0) *
            ∏ j : Fin L', R (z (Fin.last k')) (w j)
              (lam - ∑ a : Fin k', Pi.single (bend a.castSucc) γ - j.1 • Pi.single (Fin.last N') γ)
              (c, Fin.last N') (c, Fin.last N')) :=
    Finset.sum_congr rfl fun vMid _ ↦ by
      rw [hout_init, hout_last, singleRow_freeze_left hIce hc]
  rw [hsum, Finset.sum_eq_single (fun _ ↦ Fin.last N')
    (fun vMid _ hne ↦ by rw [ite_eq_right (fun h ↦ hne h.2), zero_mul, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases hb : bend (Fin.last k') = c
  · have hcond : bend (Fin.last k') = c ∧ (fun _ : Fin L' ↦ Fin.last N') = fun _ ↦ Fin.last N' :=
      ⟨hb, rfl⟩
    rw [ite_eq_left hcond, ite_eq_left hb, one_mul, one_mul]
    by_cases hlg : layerGridRow R γ (Fin.init z) w lam (Fin.init bend) (fun _ ↦ Fin.last N')
        (fun _ ↦ Fin.last N') topOut = 0
    · rw [hlg, zero_mul, mul_zero]
    · have hcons := layerGridRow_shift_conservation hIce (Fin.init z) w lam (Fin.init bend)
        (fun _ ↦ Fin.last N') (fun _ ↦ Fin.last N') topOut hlg
      simp only [Fin.init_def, Finset.sum_const, Finset.card_fin] at hcons
      have hlam_eq : ∀ j : Fin L',
          lam - ∑ a : Fin k', Pi.single (bend a.castSucc) γ - j.1 • Pi.single (Fin.last N') γ =
            (lam - ∑ i : Fin L', Pi.single (topOut i) γ) +
              ((L' : ℤ) - (k' : ℤ) - (j.1 : ℤ)) • Pi.single (Fin.last N') γ := by
        intro j
        have hsum_in : (∑ a : Fin k', (Pi.single (bend a.castSucc) γ : Fin (N' + 1) → K)) =
            k' • Pi.single (Fin.last N') γ + ∑ i : Fin L', Pi.single (topOut i) γ -
              L' • Pi.single (Fin.last N') γ := by
          calc
            (∑ a : Fin k', (Pi.single (bend a.castSucc) γ : Fin (N' + 1) → K))
              = ((∑ a : Fin k', Pi.single (bend a.castSucc) γ) + L' • Pi.single (Fin.last N') γ) -
                  L' • Pi.single (Fin.last N') γ := by abel
            _ = k' • Pi.single (Fin.last N') γ + ∑ i : Fin L', Pi.single (topOut i) γ -
                  L' • Pi.single (Fin.last N') γ := by rw [hcons]
        rw [hsum_in]
        have hz_eq : ((L' : ℤ) - (k' : ℤ) - (j.1 : ℤ)) •
            (Pi.single (Fin.last N') γ : Fin (N' + 1) → K) =
            L' • Pi.single (Fin.last N') γ - k' • Pi.single (Fin.last N') γ -
              j.1 • Pi.single (Fin.last N') γ := by
          simp only [sub_zsmul, natCast_zsmul]; abel
        rw [hz_eq]; abel
      rw [mul_comm]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ by rw [hlam_eq j]) rfl
  · simp [hb]

theorem layerGrid_cast_left {N K1 K2 N1 N2 : ℕ}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (hK : K1 = K2) (hN : N1 = N2) (z : Fin K2 → K) (w : Fin N2 → K) (lam : Fin N → K)
    (auxIn : Fin K2 → Fin N) (botIn : Fin N2 → Fin N)
    (auxOut : Fin K2 → Fin N) (topOut : Fin N2 → Fin N) :
    layerGrid R γ (z ∘ Fin.cast hK) (w ∘ Fin.cast hN) lam
        (auxIn ∘ Fin.cast hK) (botIn ∘ Fin.cast hN)
        (auxOut ∘ Fin.cast hK) (topOut ∘ Fin.cast hN) =
      layerGrid R γ z w lam auxIn botIn auxOut topOut := by
  subst hK; subst hN; rfl

theorem lowerLayersWeight_cast_left {N : ℕ}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (p : ℕ) {k1 k2 : Fin (p + 1) → ℕ} (hk : k1 = k2)
    {LI1 LI2 : Fin p → ℕ} (hLI : LI1 = LI2) {LII1 LII2 : Fin p → ℕ} (hLII : LII1 = LII2)
    (x : (q : Fin p) → Fin (k2 q.castSucc) → K) (x_top : Fin (k2 (Fin.last p)) → K)
    (y_I : (q : Fin p) → Fin (LI2 q) → K) (y_II : (q : Fin p) → Fin (LII2 q) → K)
    (col_I : (q : Fin p) → Fin (LI2 q) → Fin N) (col_II : (q : Fin p) → Fin (LII2 q) → Fin N)
    (rowCol : Fin p → Fin N) (leftInit : Fin (k2 0) → Fin N) (lamNext : Fin N → K)
    (bendTop : Fin (k2 (Fin.last p)) → Fin N) :
    lowerLayersWeight R γ p k1 LI1 LII1
        (fun q ↦ x q ∘ Fin.cast (congrFun hk q.castSucc)) (x_top ∘ Fin.cast (congrFun hk _))
        (fun q ↦ y_I q ∘ Fin.cast (congrFun hLI q)) (fun q ↦ y_II q ∘ Fin.cast (congrFun hLII q))
        (fun q ↦ col_I q ∘ Fin.cast (congrFun hLI q))
        (fun q ↦ col_II q ∘ Fin.cast (congrFun hLII q))
        rowCol (leftInit ∘ Fin.cast (congrFun hk 0)) lamNext
        (bendTop ∘ Fin.cast (congrFun hk (Fin.last p))) =
      lowerLayersWeight R γ p k2 LI2 LII2 x x_top y_I y_II col_I col_II rowCol leftInit lamNext
        bendTop := by
  subst hk; subst hLI; subst hLII; rfl

theorem mergedVarFin_snoc_mid {α : Type*} {L1 k' L2 : ℕ}
    (vI : Fin L1 → α) (u : Fin (k' + 1) → α) (vII : Fin L2 → α) :
    mergedVarFin vI u vII =
      (mergedVarFin vI (Fin.init u) (Fin.cons (u (Fin.last k')) vII)) ∘
        Fin.cast (by omega) := by
  ext idx; simp only [Function.comp_apply, mergedVarFin_def, Fin.val_cast]
  by_cases h1 : idx.1 < L1
  · simp [h1]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : idx.1 < L1 + k'
    · have h2' : idx.1 < L1 + (k' + 1) := by omega
      simp only [h2, h2', ↓reduceDIte, Fin.init_def]; congr 1
    · simp only [h2, ↓reduceDIte]
      by_cases h3 : idx.1 < L1 + (k' + 1)
      · have heq : idx.1 - L1 = k' := by omega
        have hz : idx.1 - (L1 + k') = 0 := by omega
        simp only [h3, ↓reduceDIte]
        have hidx1 : (⟨idx.1 - L1, by omega⟩ : Fin (k' + 1)) = Fin.last k' := Fin.ext heq
        have hidx2 : (⟨idx.1 - (L1 + k'), by omega⟩ : Fin (L2 + 1)) = 0 := Fin.ext hz
        rw [hidx1, hidx2, Fin.cons_zero]
      · simp only [h3, ↓reduceDIte]
        have hidx : (⟨idx.1 - (L1 + k'), by omega⟩ : Fin (L2 + 1)) =
            (⟨idx.1 - (L1 + (k' + 1)), by omega⟩ : Fin L2).succ := Fin.ext (by simp; omega)
        rw [hidx, Fin.cons_succ]

theorem mergedVarFin_congr {α : Type*} {L1 K2 L2 L1' K2' L2' : ℕ}
    (h1 : L1 = L1') (h2 : K2 = K2') (h3 : L2 = L2')
    (a1 : Fin L1 → α) (a2 : Fin L1' → α) (ha : a1 = a2 ∘ Fin.cast h1)
    (b1 : Fin K2 → α) (b2 : Fin K2' → α) (hb : b1 = b2 ∘ Fin.cast h2)
    (c1 : Fin L2 → α) (c2 : Fin L2' → α) (hc : c1 = c2 ∘ Fin.cast h3) :
    mergedVarFin a1 b1 c1 =
      mergedVarFin a2 b2 c2 ∘ Fin.cast (by subst h1; subst h2; subst h3; rfl) := by
  subst h1; subst h2; subst h3; subst ha; subst hb; subst hc; rfl

/-- Restrict a color in `Fin (N' + 1)` distinct from `Fin.last N'` down to `Fin N'`. -/
def restrictColor {N' : ℕ} {c : Fin (N' + 1)} (hc : c ≠ Fin.last N') : Fin N' :=
  ⟨c.1, Fin.val_lt_last hc⟩

theorem castSucc_restrictColor {N' : ℕ} {c : Fin (N' + 1)} (hc : c ≠ Fin.last N') :
    (restrictColor hc).castSucc = c := by ext; rfl

theorem lowerLayersWeight_succ_eq_multiLayerPsiColor {m' : ℕ}
    {R : K → K → (Fin (m' + 3) → K) →
      Matrix (Fin (m' + 3) × Fin (m' + 3)) (Fin (m' + 3) × Fin (m' + 3)) K} {γ : K}
    (hIce : IsIceVertex R)
    (k : Fin (m' + 2) → ℕ) (L_I L_II : Fin (m' + 1) → ℕ)
    (x_low : (q : Fin (m' + 1)) → Fin (k q.castSucc) → K)
    (x_top : Fin (k (Fin.last (m' + 1))) → K)
    (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K)
    (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K)
    (col_I : (q : Fin (m' + 1)) → Fin (L_I q) → Fin (m' + 3))
    (col_II : (q : Fin (m' + 1)) → Fin (L_II q) → Fin (m' + 3))
    (lam : Fin (m' + 3) → K) (bend : Fin (k (Fin.last (m' + 1))) → Fin (m' + 3))
    (hcol_I : ∀ q j, col_I q j ≠ Fin.last (m' + 2))
    (hcol_II : ∀ q j, col_II q j ≠ Fin.last (m' + 2))
    (hbend : ∀ a, bend a ≠ Fin.last (m' + 2)) :
    let lamNext : Fin (m' + 2) → K :=
      Fin.init (lam + ∑ j : Fin (L_I (Fin.last m')), Pi.single (col_I (Fin.last m') j) γ)
    lowerLayersWeight R γ (m' + 1) k L_I L_II x_low x_top y_I y_II col_I col_II
        (fun q ↦ q.succ.castSucc) (fun _ ↦ 0) lam bend =
      multiLayerPsiColor (restrictR (lam (Fin.last (m' + 2))) R) γ
        (fun q ↦ k q.castSucc) (fun q ↦ L_I q.castSucc) (fun q ↦ L_II q.castSucc)
        (L_I (Fin.last m') + k (Fin.last (m' + 1)) + L_II (Fin.last m'))
        x_low (fun q ↦ y_I q.castSucc) (fun q ↦ y_II q.castSucc)
        (mergedVarFin (y_I (Fin.last m')) x_top (y_II (Fin.last m')))
        (fun q j ↦ restrictColor (hcol_I q.castSucc j))
        (fun q j ↦ restrictColor (hcol_II q.castSucc j))
        (mergedVarFin (fun j ↦ restrictColor (hcol_I (Fin.last m') j))
          (fun a ↦ restrictColor (hbend a))
          (fun j ↦ restrictColor (hcol_II (Fin.last m') j)))
        lamNext := by
  dsimp only
  let lamThis := lam + ∑ j : Fin (L_I (Fin.last m')), Pi.single (col_I (Fin.last m') j) γ
  have hlamThis_last : lamThis (Fin.last (m' + 2)) = lam (Fin.last (m' + 2)) := by
    simp only [lamThis, Pi.add_apply, Finset.sum_apply, Pi.single_apply]
    have h0 : (∑ j : Fin (L_I (Fin.last m')),
        if Fin.last (m' + 2) = col_I (Fin.last m') j then γ else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hcol_I (Fin.last m') j h.symm
    rw [h0, add_zero]
  have hsnoc : Fin.snoc (Fin.init lamThis) (lam (Fin.last (m' + 2))) = lamThis := by
    rw [← hlamThis_last, Fin.snoc_init_self]
  rw [lowerLayersWeight_succ, multiLayerPsiColor_def]
  have htop_merged :
      mergedVarFin (col_I (Fin.last m')) bend (col_II (Fin.last m')) =
      Fin.castSucc ∘ mergedVarFin (fun j ↦ restrictColor (hcol_I (Fin.last m') j))
        (fun a ↦ restrictColor (hbend a))
        (fun j ↦ restrictColor (hcol_II (Fin.last m') j)) := by
    rw [mergedVarFin_comp_castSucc]
    ext idx; simp only [mergedVarFin_def, Function.comp_apply, castSucc_restrictColor]
  rw [sum_fin_succ_ne_last _ ?_]
  · refine Finset.sum_congr rfl fun bendPrev' _ ↦ ?_
    have hllw := lowerLayersWeight_castSucc (lam (Fin.last (m' + 2))) (γ := γ) hIce m'
      (fun q ↦ k q.castSucc) (fun q ↦ L_I q.castSucc) (fun q ↦ L_II q.castSucc)
      (fun q ↦ x_low q.castSucc) (x_low (Fin.last m'))
      (fun q ↦ y_I q.castSucc) (fun q ↦ y_II q.castSucc)
      (fun q j ↦ restrictColor (hcol_I q.castSucc j))
      (fun q j ↦ restrictColor (hcol_II q.castSucc j))
      (fun q ↦ q.succ.castSucc) (fun _ ↦ 0) (Fin.init lamThis) bendPrev'
    have hlg := layerGrid_castSucc (lam (Fin.last (m' + 2))) (γ := γ) hIce
      (x_low (Fin.last m'))
      (mergedVarFin (y_I (Fin.last m')) x_top (y_II (Fin.last m')))
      (Fin.init lamThis) bendPrev'
      (fun _ ↦ Fin.last (m' + 1)) (fun _ ↦ Fin.last (m' + 1))
      (mergedVarFin (fun j ↦ restrictColor (hcol_I (Fin.last m') j))
        (fun a ↦ restrictColor (hbend a))
        (fun j ↦ restrictColor (hcol_II (Fin.last m') j)))
    rw [hsnoc] at hllw hlg
    have hcI_eq :
        (fun q : Fin m' ↦ Fin.castSucc ∘ fun j ↦ restrictColor (hcol_I q.castSucc j)) =
        fun q : Fin m' ↦ col_I q.castSucc :=
      funext fun q ↦ funext fun j ↦ castSucc_restrictColor (hcol_I q.castSucc j)
    have hcII_eq :
        (fun q : Fin m' ↦ Fin.castSucc ∘ fun j ↦ restrictColor (hcol_II q.castSucc j)) =
        fun q : Fin m' ↦ col_II q.castSucc :=
      funext fun q ↦ funext fun j ↦ castSucc_restrictColor (hcol_II q.castSucc j)
    have hrc_eq : (Fin.castSucc ∘ fun q : Fin m' ↦ (q.succ.castSucc : Fin (m' + 2))) =
        fun q ↦ (q.castSucc.succ.castSucc : Fin (m' + 3)) := funext fun q ↦ by ext; simp
    have hli_eq : (Fin.castSucc ∘ fun _ : Fin ((fun q : Fin (m' + 1) ↦ k q.castSucc) 0) ↦
        (0 : Fin (m' + 2))) = fun _ ↦ 0 := rfl
    have hbot_eq :
        (Fin.castSucc ∘ fun _ : Fin (L_I (Fin.last m') + k (Fin.last (m' + 1)) +
          L_II (Fin.last m')) ↦ Fin.last (m' + 1)) =
        fun _ ↦ (Fin.last m').succ.castSucc := funext fun _ ↦ by ext; simp
    rw [hcI_eq, hcII_eq, hrc_eq, hli_eq] at hllw
    rw [hbot_eq, ← htop_merged] at hlg
    exact congrArg₂ (· * ·) hllw hlg
  · rintro bendPrev ⟨a, ha⟩
    have h0 : layerGrid R γ (x_low (Fin.last m'))
        (mergedVarFin (y_I (Fin.last m')) x_top (y_II (Fin.last m')))
        lamThis bendPrev (fun _ ↦ (Fin.last m').succ.castSucc)
        (fun _ ↦ (Fin.last m').succ.castSucc)
        (mergedVarFin (col_I (Fin.last m')) bend (col_II (Fin.last m'))) = 0 := by
      by_contra hnz
      refine (layerGrid_ne_last hIce _ _ _ _ _ _ _ (fun _ ↦ ?_) (fun idx ↦ ?_) hnz).1 a ha
      · exact (Fin.castSucc_lt_last _).ne
      · rw [htop_merged]; exact (Fin.castSucc_lt_last _).ne
    rw [h0, mul_zero]

end BaseFreezing

end Papers.arxiv_2412_13561
