module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irena Hrastnik Ladinek, "Optimal
   $L(2,1)$-labeling of certain strong graph bundles cycles over cycles", arXiv:2411.18992,
   https://arxiv.org/abs/2411.18992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceLabeling
public import PaperLib.Combinatorics.SimpleGraph.GraphBundle

/-!
# Preliminaries for $L(2, 1)$-Labelings of Strong Graph Bundles of Cycles over Cycles

Formalization of the graph-bundle preliminaries, single-twist normal form, $K_2$-seam
decomposition, Griggs--Yeh $\Delta + 2$ lower bound, degree-$8$ regularity, lower bound
$\lambda(C_m \boxtimes^{\sigma_\ell} C_n) \ge 10$, periodic labelings $f_a$ and $g_a$, and
coordinate-shift interfaces for `pathGraph m ⊠ cycleGraph n` and the bundle seam from Irena
Hrastnik Ladinek's *Optimal $L(2,1)$-labeling of certain strong graph bundles cycles over cycles*
(`arXiv:2411.18992`). All declarations are proved under standard Lean axioms.

## Main declarations

- **Bundles & labelings**: `cyclicCycleBundle`, `cyclicCycleBundle_def`, `cyclicCycleBundle_adj`,
  `instDecidableRelCyclicCycleBundleAdj`, `pathGraph_strongProd_le_cyclicCycleBundle`, `fLabel`,
  `fLabel_def`, `coe_fLabel`, `fLabel_le_ten`, `gLabel`, `gLabel_def`, `coe_gLabel`,
  `gLabel_le_ten`.
- **Lower bound, normal form & $K_2$-seam**: `lemma_one_griggs_yeh`, `cycleBundleNormalIso`,
  `cycleBundle_normalForm_lambdaNumber_eq`, `cyclicCycleBundleNormalIso`,
  `cyclicCycleBundle_normalForm_lambdaNumber_eq`, `cycleStrongBundle_adj_iff_path_or_k2Seam`,
  `k2StrongProd_seam_adj_iff`.
- **Regularity & $\lambda \ge 10$**: `isRegularOfDegree_eight_cyclicCycleBundle`,
  `maxDegree_cyclicCycleBundle_eq_eight`, `cyclicCycleBundle_lambda_ge_ten`.
- **Coordinate shifts & seam**: `pathGraph_adj_iff_exists_shift`,
  `cycleGraph_adj_iff_exists_shift`, `pathProd_cycle_adj_exists_shifts`,
  `pathProd_cycle_edist_eq_two_exists_shifts`, `cyclicCycleBundle_seam_adj_iff`,
  `cyclicCycleBundle_adj_iff_path_or_seam`, `cyclicCycleBundle_edist_eq_two_cases`.

## Source correspondence

`main.tex`:
- Section 2 (lines 87--138): `cyclicCycleBundle`, `cycleBundleNormalIso`,
  `cycleBundle_normalForm_lambdaNumber_eq`, `cyclicCycleBundleNormalIso`,
  `cyclicCycleBundle_normalForm_lambdaNumber_eq`, `cycleStrongBundle_adj_iff_path_or_k2Seam`,
  `k2StrongProd_seam_adj_iff`.
- Section 2, `\label{lemma 1}` (lines 142--145): `lemma_one_griggs_yeh`.
- Section 3 (lines 177--189): `fLabel`, `gLabel`, coordinate-shift/seam lemmas,
  `isRegularOfDegree_eight_cyclicCycleBundle`, and `cyclicCycleBundle_lambda_ge_ten`.

## Formalization Notes

None for the declarations formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2411_18992

open SimpleGraph

/-! ### 1. Cyclic Cycle Bundles and Periodic Labelings -/

section BundleAndLabelings

/-- The single-twist strong graph bundle $C_m \boxtimes^{\sigma_\ell} C_n$ over the `m`-cycle
(`3 ≤ m`) with fiber `cycleGraph n` and monodromy `cycleShiftIso n ℓ`. -/
def cyclicCycleBundle (m : ℕ) (hm : 3 ≤ m) (n : ℕ) (ℓ : ℤ) :
    SimpleGraph (Fin m × Fin n) :=
  cycleStrongBundle m hm (cycleGraph n) (cycleShiftIso n ℓ)

lemma cyclicCycleBundle_def (m : ℕ) (hm : 3 ≤ m) (n : ℕ) (ℓ : ℤ) :
    cyclicCycleBundle m hm n ℓ =
      cycleStrongBundle m hm (cycleGraph n) (cycleShiftIso n ℓ) := rfl

@[simp, grind =]
lemma cyclicCycleBundle_adj {m : ℕ} {hm : 3 ≤ m} {n : ℕ} {ℓ : ℤ} {x y : Fin m × Fin n} :
    (cyclicCycleBundle m hm n ℓ).Adj x y ↔
      (x.1 = y.1 ∧ (cycleGraph n).Adj x.2 y.2) ∨
      ((cycleGraph m).Adj x.1 y.1 ∧
        (y.2 = cycleTwist m hm (cycleShiftIso n ℓ) x.1 y.1 x.2 ∨
          (cycleGraph n).Adj (cycleTwist m hm (cycleShiftIso n ℓ) x.1 y.1 x.2) y.2)) :=
  Iff.rfl

/-- Adjacency in `cyclicCycleBundle m hm n ℓ` is decidable. -/
instance instDecidableRelCyclicCycleBundleAdj (m : ℕ) (hm : 3 ≤ m) (n : ℕ) (ℓ : ℤ) :
    DecidableRel (cyclicCycleBundle m hm n ℓ).Adj :=
  inferInstanceAs <|
    DecidableRel (cycleStrongBundle m hm (cycleGraph n) (cycleShiftIso n ℓ)).Adj

/-- The spanning product `pathGraph m ⊠ cycleGraph n` is a spanning subgraph of
`cyclicCycleBundle m hm n ℓ`. -/
theorem pathGraph_strongProd_le_cyclicCycleBundle (m : ℕ) (hm : 3 ≤ m) (n : ℕ) (ℓ : ℤ) :
    pathGraph m ⊠ cycleGraph n ≤ cyclicCycleBundle m hm n ℓ := by
  rw [cyclicCycleBundle_def]
  exact pathGraph_strongProd_le_cycleStrongBundle m hm (cycleGraph n) (cycleShiftIso n ℓ)

/-- Periodic labeling $f_a(i, j) = (2i + (4 + a)j) \bmod 11$ on `Fin m × Fin n`. -/
def fLabel {m n : ℕ} (a : ℕ) (v : Fin m × Fin n) : ℕ :=
  ((2 * (v.1 : ℤ) + (4 + (a : ℤ)) * (v.2 : ℤ)) % 11).toNat

lemma fLabel_def {m n : ℕ} (a : ℕ) (v : Fin m × Fin n) :
    fLabel a v = ((2 * (v.1 : ℤ) + (4 + (a : ℤ)) * (v.2 : ℤ)) % 11).toNat := rfl

lemma coe_fLabel {m n : ℕ} (a : ℕ) (v : Fin m × Fin n) :
    (fLabel a v : ℤ) = (2 * (v.1 : ℤ) + (4 + (a : ℤ)) * (v.2 : ℤ)) % 11 := by
  rw [fLabel_def]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem fLabel_le_ten {m n : ℕ} (a : ℕ) (v : Fin m × Fin n) : fLabel a v ≤ 10 := by
  have h : (fLabel a v : ℤ) < 11 := by rw [coe_fLabel]; exact Int.emod_lt_of_pos _ (by decide)
  omega

/-- Periodic labeling $g_a(i, j) = ((4 + a)i + 2j) \bmod 11$ on `Fin m × Fin n`. -/
def gLabel {m n : ℕ} (a : ℕ) (v : Fin m × Fin n) : ℕ :=
  (((4 + (a : ℤ)) * (v.1 : ℤ) + 2 * (v.2 : ℤ)) % 11).toNat

lemma gLabel_def {m n : ℕ} (a : ℕ) (v : Fin m × Fin n) :
    gLabel a v = (((4 + (a : ℤ)) * (v.1 : ℤ) + 2 * (v.2 : ℤ)) % 11).toNat := rfl

lemma coe_gLabel {m n : ℕ} (a : ℕ) (v : Fin m × Fin n) :
    (gLabel a v : ℤ) = ((4 + (a : ℤ)) * (v.1 : ℤ) + 2 * (v.2 : ℤ)) % 11 := by
  rw [gLabel_def]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem gLabel_le_ten {m n : ℕ} (a : ℕ) (v : Fin m × Fin n) : gLabel a v ≤ 10 := by
  have h : (gLabel a v : ℤ) < 11 := by rw [coe_gLabel]; exact Int.emod_lt_of_pos _ (by decide)
  omega

end BundleAndLabelings

/-! ### 2. Griggs--Yeh Lower Bound, Normal Form, and $K_2$-Seam Decomposition -/

section LowerBoundAndNormalForm

/-- Griggs--Yeh $\Delta + 2$ lower bound: if a finite simple graph `G` has maximum degree
`Δ ≥ 2` and contains three vertices `u, v, w` of degree `Δ` with `v ≠ w`, `G.Adj u v`, and
`G.Adj u w`, then `G.maxDegree + 2 ≤ G.lambdaNumber`. -/
theorem lemma_one_griggs_yeh {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 2 ≤ G.maxDegree) {u v w : V} (hvw : v ≠ w)
    (hdu : G.degree u = G.maxDegree) (hdv : G.degree v = G.maxDegree)
    (hdw : G.degree w = G.maxDegree) (huv : G.Adj u v) (huw : G.Adj u w) :
    G.maxDegree + 2 ≤ G.lambdaNumber :=
  maxDegree_add_two_le_lambdaNumber hΔ huv.ne huw.ne hvw hdu hdv hdw huv huw

/-- Single-twist normal form isomorphism for strong graph bundles over `cycleGraph m` (`3 ≤ m`):
any edge-symmetric transition family `σ` is isomorphic to `cycleStrongBundle m hm H
(cycleMonodromy m hm σ)`. -/
def cycleBundleNormalIso {W : Type*} (m : ℕ) (hm : 3 ≤ m) (H : SimpleGraph W)
    (σ : Fin m → Fin m → (H ≃g H))
    (hσ : ∀ ⦃u v : Fin m⦄, (cycleGraph m).Adj u v → σ v u = (σ u v).symm) :
    (cycleGraph m).strongBundle H σ hσ ≃g
      cycleStrongBundle m hm H (cycleMonodromy m hm σ) :=
  cycleStrongBundleNormalIso m hm H σ hσ

/-- Invariance of `lambdaNumber` under single-twist normal form reduction over `cycleGraph m`
(`3 ≤ m`). -/
theorem cycleBundle_normalForm_lambdaNumber_eq {W : Type*} (m : ℕ) (hm : 3 ≤ m)
    (H : SimpleGraph W) (σ : Fin m → Fin m → (H ≃g H))
    (hσ : ∀ ⦃u v : Fin m⦄, (cycleGraph m).Adj u v → σ v u = (σ u v).symm) :
    ((cycleGraph m).strongBundle H σ hσ).lambdaNumber =
      (cycleStrongBundle m hm H (cycleMonodromy m hm σ)).lambdaNumber :=
  (cycleBundleNormalIso m hm H σ hσ).lambdaNumber_eq

/-- Specialization of the single-twist normal form isomorphism to fiber `cycleGraph n` when
`cycleMonodromy m hm σ = cycleShiftIso n ℓ`. -/
def cyclicCycleBundleNormalIso (m : ℕ) (hm : 3 ≤ m) (n : ℕ) (ℓ : ℤ)
    (σ : Fin m → Fin m → (cycleGraph n ≃g cycleGraph n))
    (hσ : ∀ ⦃u v : Fin m⦄, (cycleGraph m).Adj u v → σ v u = (σ u v).symm)
    (hmono : cycleMonodromy m hm σ = cycleShiftIso n ℓ) :
    (cycleGraph m).strongBundle (cycleGraph n) σ hσ ≃g cyclicCycleBundle m hm n ℓ where
  toEquiv := (cycleBundleNormalIso m hm (cycleGraph n) σ hσ).toEquiv
  map_rel_iff' := by
    rw [cyclicCycleBundle_def, ← hmono]
    exact (cycleBundleNormalIso m hm (cycleGraph n) σ hσ).map_rel_iff

/-- Invariance of `lambdaNumber` for bundles over `cycleGraph m` (`3 ≤ m`) with fiber
`cycleGraph n` and monodromy `cycleShiftIso n ℓ`. -/
theorem cyclicCycleBundle_normalForm_lambdaNumber_eq (m : ℕ) (hm : 3 ≤ m) (n : ℕ) (ℓ : ℤ)
    (σ : Fin m → Fin m → (cycleGraph n ≃g cycleGraph n))
    (hσ : ∀ ⦃u v : Fin m⦄, (cycleGraph m).Adj u v → σ v u = (σ u v).symm)
    (hmono : cycleMonodromy m hm σ = cycleShiftIso n ℓ) :
    ((cycleGraph m).strongBundle (cycleGraph n) σ hσ).lambdaNumber =
      (cyclicCycleBundle m hm n ℓ).lambdaNumber :=
  (cyclicCycleBundleNormalIso m hm n ℓ σ hσ hmono).lambdaNumber_eq

private lemma k2StrongProd_adj_ne {W : Type*} {H : SimpleGraph W} {a b : Fin 2}
    (hab : a ≠ b) (u v : W) :
    ((⊤ : SimpleGraph (Fin 2)) ⊠ H).Adj (a, u) (b, v) ↔ u = v ∨ H.Adj u v := by
  simp [strongProd_adj, hab]

/-- Exact $K_2 \boxtimes H$ seam decomposition of `cycleStrongBundle m hm H α`: edges are either
edges of `pathGraph m ⊠ H` or seam edges obtained by gluing `K_2 ⊠ H` between fibers `m - 1`
and `0` along `(0, u) ↦ (m - 1, u)` and `(1, v) ↦ (0, α v)`. -/
theorem cycleStrongBundle_adj_iff_path_or_k2Seam {W : Type*} {H : SimpleGraph W}
    {m : ℕ} (hm : 3 ≤ m) (α : H ≃g H) (x y : Fin m × W) :
    (cycleStrongBundle m hm H α).Adj x y ↔
      (pathGraph m ⊠ H).Adj x y ∨
      (x.1.val + 1 = m ∧ y.1.val = 0 ∧ ∃ v : W,
        y.2 = α v ∧ ((⊤ : SimpleGraph (Fin 2)) ⊠ H).Adj (0, x.2) (1, v)) ∨
      (x.1.val = 0 ∧ y.1.val + 1 = m ∧ ∃ u : W,
        x.2 = α u ∧ ((⊤ : SimpleGraph (Fin 2)) ⊠ H).Adj (1, u) (0, y.2)) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [cycleStrongBundle_adj_iff_path_or_seam hm]
  refine or_congr_right (or_congr ?_ ?_)
  · refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro (hy | hadj)
      · exact ⟨x.2, hy, (k2StrongProd_adj_ne h01 x.2 x.2).mpr (Or.inl rfl)⟩
      · exact ⟨α.symm y.2, by simp, (k2StrongProd_adj_ne h01 x.2 (α.symm y.2)).mpr
          (Or.inr (α.map_rel_iff.mp (by simpa using hadj)))⟩
    · rintro ⟨v, hy, hk2⟩; rw [hy]
      exact ((k2StrongProd_adj_ne h01 x.2 v).mp hk2).elim
        (fun h ↦ Or.inl (congrArg α h.symm)) (fun h ↦ Or.inr (α.map_rel_iff.mpr h))
  · refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro (hy | hadj)
      · exact ⟨α.symm x.2, by simp, (k2StrongProd_adj_ne h01.symm (α.symm x.2) y.2).mpr
          (Or.inl (by simp [hy]))⟩
      · exact ⟨α.symm x.2, by simp,
          (k2StrongProd_adj_ne h01.symm (α.symm x.2) y.2).mpr (Or.inr hadj)⟩
    · rintro ⟨u, hx, hk2⟩
      exact ((k2StrongProd_adj_ne h01.symm u y.2).mp hk2).elim
        (fun h ↦ Or.inl (by simp [hx, h])) (fun h ↦ Or.inr (by simpa [hx] using h))

/-- Seam gluing correspondence: `(0, u)` is adjacent to `(1, v)` in `K_2 ⊠ H` if and only if
`(m - 1, u)` is adjacent to `(0, α v)` in `cycleStrongBundle m hm H α`. -/
theorem k2StrongProd_seam_adj_iff {W : Type*} {H : SimpleGraph W} {m : ℕ} (hm : 3 ≤ m)
    (α : H ≃g H) (u v : W) :
    ((⊤ : SimpleGraph (Fin 2)) ⊠ H).Adj (0, u) (1, v) ↔
      (cycleStrongBundle m hm H α).Adj (⟨m - 1, by omega⟩, u) (⟨0, by omega⟩, α v) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [cycleStrongBundle_adj_iff_path_or_seam hm, k2StrongProd_adj_ne h01]
  constructor
  · intro huv; refine Or.inr (Or.inl ⟨by dsimp; omega, rfl, ?_⟩)
    exact huv.elim (fun h ↦ Or.inl (congrArg α h.symm)) (fun h ↦ Or.inr (α.map_rel_iff.mpr h))
  · rintro (hpath | ⟨_, _, hseam⟩ | ⟨hz, _⟩)
    · rw [strongProd_adj] at hpath
      rcases hpath.2.1 with heq | hadj
      · have h0 : m - 1 = 0 := congrArg Fin.val heq; omega
      · rw [pathGraph_adj] at hadj; dsimp at hadj; omega
    · exact hseam.elim (fun h ↦ Or.inl (α.injective h).symm) (fun h ↦ Or.inr (α.map_rel_iff.mp h))
    · dsimp at hz; omega

end LowerBoundAndNormalForm

/-! ### 3. Degree-8 Regularity and $\lambda \ge 10$ Lower Bound -/

section RegularityAndLowerBound

/-- Every cyclic cycle bundle `cyclicCycleBundle m hm n ℓ` with `3 ≤ m` and `3 ≤ n` is
regular of degree `8`. -/
theorem isRegularOfDegree_eight_cyclicCycleBundle {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (ℓ : ℤ) : (cyclicCycleBundle m hm n ℓ).IsRegularOfDegree 8 := fun x ↦ by
  have hreg := isRegularOfDegree_eight_cycleStrongBundle hm hn (cycleShiftIso n ℓ) x
  convert hreg; exact cyclicCycleBundle_def m hm n ℓ

/-- Every cyclic cycle bundle `cyclicCycleBundle m hm n ℓ` with `3 ≤ m` and `3 ≤ n` has
maximum degree `8`. -/
theorem maxDegree_cyclicCycleBundle_eq_eight {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (ℓ : ℤ) :
    (cyclicCycleBundle m hm n ℓ).maxDegree = 8 := by
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  exact (isRegularOfDegree_eight_cyclicCycleBundle hm hn ℓ).maxDegree_eq

/-- Lower bound $\lambda(C_m \boxtimes^{\sigma_\ell} C_n) \ge 10$ for `3 ≤ m`, `3 ≤ n`, and
`ℓ : ℤ`, via `lemma_one_griggs_yeh` on `(0, 0)`, `(0, 1)`, and `(1, 0)`. -/
theorem cyclicCycleBundle_lambda_ge_ten {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (ℓ : ℤ) :
    10 ≤ (cyclicCycleBundle m hm n ℓ).lambdaNumber := by
  let u : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let v : Fin m × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let w : Fin m × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have hreg := isRegularOfDegree_eight_cyclicCycleBundle hm hn ℓ
  have hmax := maxDegree_cyclicCycleBundle_eq_eight hm hn ℓ
  have hvw : v ≠ w := fun h ↦ by
    have h0 := congrArg (fun p : Fin m × Fin n ↦ p.1.val) h; dsimp [v, w] at h0; omega
  have hsub := pathGraph_strongProd_le_cyclicCycleBundle m hm n ℓ
  have huv : (cyclicCycleBundle m hm n ℓ).Adj u v := hsub <| by
    rw [strongProd_adj]
    refine ⟨fun h ↦ by {
        have h0 := congrArg (fun p : Fin m × Fin n ↦ p.2.val) h; dsimp [u, v] at h0; omega },
      Or.inl rfl, Or.inr (pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl rfl)))⟩
  have huw : (cyclicCycleBundle m hm n ℓ).Adj u w := hsub <| by
    rw [strongProd_adj]
    refine ⟨fun h ↦ by {
        have h0 := congrArg (fun p : Fin m × Fin n ↦ p.1.val) h; dsimp [u, w] at h0; omega },
      Or.inr (pathGraph_adj.mpr (Or.inl rfl)), Or.inl rfl⟩
  have hle := lemma_one_griggs_yeh (cyclicCycleBundle m hm n ℓ) (by omega) hvw
    ((hreg u).trans hmax.symm) ((hreg v).trans hmax.symm) ((hreg w).trans hmax.symm) huv huw
  rw [hmax] at hle; exact hle

end RegularityAndLowerBound

/-! ### 4. Coordinate-Shift and Seam Characterizations -/

section CoordinateShifts

/-- Coordinate-shift characterization of adjacency in `pathGraph m`. -/
theorem pathGraph_adj_iff_exists_shift {m : ℕ} {i₁ i₂ : Fin m} :
    (pathGraph m).Adj i₁ i₂ ↔
      ∃ i' : ℤ, (i' = -1 ∨ i' = 1) ∧ (i₂ : ℤ) = (i₁ : ℤ) + i' := by
  rw [pathGraph_adj]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨1, Or.inr rfl, by omega⟩) (fun h2 ↦ ⟨-1, Or.inl rfl, by omega⟩),
    fun ⟨_, hi, h⟩ ↦ hi.elim (fun h1 ↦ Or.inr (by omega)) (fun h2 ↦ Or.inl (by omega))⟩

private lemma cycleShiftFun_one_eq_add_one {k : ℕ} (a : Fin (k + 2)) :
    cycleShiftFun (k + 2) 1 a = a + 1 := by
  apply Fin.ext; rw [← Int.ofNat_inj, coe_cycleShiftFun, Fin.val_add, Fin.val_one' (k + 2)]
  push_cast; rfl

private lemma fin_eq_add_one_iff_shift {k : ℕ} (a b : Fin (k + 2)) :
    b = a + 1 ↔ (b : ℤ) = ((a : ℤ) + 1) % ((k + 2 : ℕ) : ℤ) := by
  rw [← cycleShiftFun_one_eq_add_one, Fin.ext_iff, ← Int.ofNat_inj, coe_cycleShiftFun]

private lemma fin_add_one_eq_iff_shift {k : ℕ} (a b : Fin (k + 2)) :
    a = b + 1 ↔ (b : ℤ) = ((a : ℤ) + (-1)) % ((k + 2 : ℕ) : ℤ) := by
  rw [← cycleShiftFun_one_eq_add_one]
  have hinv : a = cycleShiftFun (k + 2) 1 b ↔ b = cycleShiftFun (k + 2) (-1) a :=
    ⟨by rintro rfl; rw [cycleShiftFun_add, neg_add_cancel, cycleShiftFun_zero],
      by rintro rfl; rw [cycleShiftFun_add, add_neg_cancel, cycleShiftFun_zero]⟩
  rw [hinv, Fin.ext_iff, ← Int.ofNat_inj, coe_cycleShiftFun]

/-- Coordinate-shift characterization of adjacency in `cycleGraph n` for `2 ≤ n`. -/
theorem cycleGraph_adj_iff_exists_shift {n : ℕ} (hn : 2 ≤ n) {j₁ j₂ : Fin n} :
    (cycleGraph n).Adj j₁ j₂ ↔
      ∃ j' : ℤ, (j' = -1 ∨ j' = 1) ∧ (j₂ : ℤ) = ((j₁ : ℤ) + j') % (n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm 1 j₂, add_comm 1 j₁,
    fin_add_one_eq_iff_shift, fin_eq_add_one_iff_shift]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨-1, Or.inl rfl, h1⟩) (fun h2 ↦ ⟨1, Or.inr rfl, h2⟩),
    fun ⟨_, hj, hj2⟩ ↦ hj.elim (fun h1 ↦ Or.inl (h1 ▸ hj2)) (fun h2 ↦ Or.inr (h2 ▸ hj2))⟩

private lemma pathProd_cycle_adj_iff_exists_shifts {m n : ℕ} (hn : 2 ≤ n)
    {v w : Fin m × Fin n} :
    (pathGraph m ⊠ cycleGraph n).Adj v w ↔
      ∃ i' j' : ℤ, (i' = -1 ∨ i' = 0 ∨ i' = 1) ∧ (j' = -1 ∨ j' = 0 ∨ j' = 1) ∧
        ¬ (i' = 0 ∧ j' = 0) ∧
        (w.1 : ℤ) = (v.1 : ℤ) + i' ∧ (w.2 : ℤ) = ((v.2 : ℤ) + j') % (n : ℤ) := by
  constructor
  · intro hadj; rw [strongProd_adj] at hadj; rcases hadj with ⟨hne, h1, h2⟩
    have hv2 : (v.2 : ℤ) = ((v.2 : ℤ) + 0) % (n : ℤ) := by
      rw [add_zero]; exact (Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr v.2.isLt)).symm
    rcases h1 with heq1 | hadj1
    · rcases h2 with heq2 | hadj2
      · exact absurd (Prod.ext heq1 heq2) hne
      · obtain ⟨j', hj', hw2⟩ := (cycleGraph_adj_iff_exists_shift hn).mp hadj2
        exact ⟨0, j', Or.inr (Or.inl rfl), hj'.imp id Or.inr,
          fun ⟨_, hj0⟩ ↦ by rcases hj' with rfl | rfl <;> omega, by rw [heq1, add_zero], hw2⟩
    · obtain ⟨i', hi', hw1⟩ := pathGraph_adj_iff_exists_shift.mp hadj1
      rcases h2 with heq2 | hadj2
      · exact ⟨i', 0, hi'.imp id Or.inr, Or.inr (Or.inl rfl),
          fun ⟨hi0, _⟩ ↦ by rcases hi' with rfl | rfl <;> omega, hw1, by rw [← heq2]; exact hv2⟩
      · obtain ⟨j', hj', hw2⟩ := (cycleGraph_adj_iff_exists_shift hn).mp hadj2
        exact ⟨i', j', hi'.imp id Or.inr, hj'.imp id Or.inr,
          fun ⟨hi0, _⟩ ↦ by rcases hi' with rfl | rfl <;> omega, hw1, hw2⟩
  · rintro ⟨i', j', hi', hj', hne, hw1, hw2⟩; rw [strongProd_adj]
    have h1 : v.1 = w.1 ∨ (pathGraph m).Adj v.1 w.1 := by
      rcases hi' with rfl | rfl | rfl
      · exact Or.inr (pathGraph_adj_iff_exists_shift.mpr ⟨-1, Or.inl rfl, hw1⟩)
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (pathGraph_adj_iff_exists_shift.mpr ⟨1, Or.inr rfl, hw1⟩)
    have h2 : v.2 = w.2 ∨ (cycleGraph n).Adj v.2 w.2 := by
      rcases hj' with rfl | rfl | rfl
      · exact Or.inr ((cycleGraph_adj_iff_exists_shift hn).mpr ⟨-1, Or.inl rfl, hw2⟩)
      · refine Or.inl (Fin.ext ?_); have hv2lt := v.2.isLt
        rw [← Int.ofNat_inj, hw2, add_zero, Int.emod_eq_of_lt (by omega) (by omega)]
      · exact Or.inr ((cycleGraph_adj_iff_exists_shift hn).mpr ⟨1, Or.inr rfl, hw2⟩)
    refine ⟨fun hvw ↦ ?_, h1, h2⟩; subst hvw
    rcases h1 with _ | hadj1
    · rcases h2 with _ | hadj2
      · rcases hj' with rfl | rfl | rfl
        · exact absurd ((cycleGraph_adj_iff_exists_shift hn).mpr ⟨-1, Or.inl rfl, hw2⟩)
            ((cycleGraph n).loopless.irrefl v.2)
        · exact hne ⟨by omega, rfl⟩
        · exact absurd ((cycleGraph_adj_iff_exists_shift hn).mpr ⟨1, Or.inr rfl, hw2⟩)
            ((cycleGraph n).loopless.irrefl v.2)
      · exact (cycleGraph n).loopless.irrefl v.2 hadj2
    · exact (pathGraph m).loopless.irrefl v.1 hadj1

/-- Coordinate-shift extraction for an edge `(pathGraph m ⊠ cycleGraph n).Adj v w` (`2 ≤ n`). -/
theorem pathProd_cycle_adj_exists_shifts {m n : ℕ} (hn : 2 ≤ n) {v w : Fin m × Fin n}
    (hadj : (pathGraph m ⊠ cycleGraph n).Adj v w) :
    ∃ i' j' : ℤ, (i' = -1 ∨ i' = 0 ∨ i' = 1) ∧ (j' = -1 ∨ j' = 0 ∨ j' = 1) ∧
      ¬ (i' = 0 ∧ j' = 0) ∧
      (w.1 : ℤ) = (v.1 : ℤ) + i' ∧ (w.2 : ℤ) = ((v.2 : ℤ) + j') % (n : ℤ) :=
  (pathProd_cycle_adj_iff_exists_shifts hn).mp hadj

/-- Coordinate-shift extraction for `(pathGraph m ⊠ cycleGraph n).edist v z = 2` (`2 ≤ n`). -/
theorem pathProd_cycle_edist_eq_two_exists_shifts {m n : ℕ} (hn : 2 ≤ n)
    {v z : Fin m × Fin n} (hd : (pathGraph m ⊠ cycleGraph n).edist v z = 2) :
    ∃ i'' j'' : ℤ, (-2 ≤ i'' ∧ i'' ≤ 2) ∧ (-2 ≤ j'' ∧ j'' ≤ 2) ∧
      ¬ (i'' = 0 ∧ j'' = 0) ∧
      (z.1 : ℤ) = (v.1 : ℤ) + i'' ∧ (z.2 : ℤ) = ((v.2 : ℤ) + j'') % (n : ℤ) := by
  obtain ⟨hne, _, w, hw⟩ := edist_eq_two_iff.mp hd
  rw [mem_commonNeighbors] at hw
  obtain ⟨i₁, j₁, hi₁, hj₁, _, hw1, hw2⟩ := pathProd_cycle_adj_exists_shifts hn hw.1
  obtain ⟨i₂, j₂, hi₂, hj₂, _, hz1, hz2⟩ := pathProd_cycle_adj_exists_shifts hn hw.2.symm
  refine ⟨i₁ + i₂, j₁ + j₂,
    by rcases hi₁ with rfl | rfl | rfl <;> rcases hi₂ with rfl | rfl | rfl <;> omega,
    by rcases hj₁ with rfl | rfl | rfl <;> rcases hj₂ with rfl | rfl | rfl <;> omega,
    fun ⟨hi0, hj0⟩ ↦ hne <| Prod.ext (Fin.ext (by omega)) (Fin.ext ?_),
    by omega, by rw [hz2, hw2, Int.emod_add_emod, add_assoc]⟩
  have hzz : (z.2 : ℤ) = ((v.2 : ℤ) + (j₁ + j₂)) % (n : ℤ) := by
    rw [hz2, hw2, Int.emod_add_emod, add_assoc]
  rw [hj0, add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr v.2.isLt)] at hzz
  omega

/-- Coordinate-shift characterization of seam edges between fiber `m - 1` and fiber `0` in
`cyclicCycleBundle m hm n ℓ`. -/
theorem cyclicCycleBundle_seam_adj_iff {m : ℕ} (hm : 3 ≤ m) {n : ℕ} (ℓ : ℤ)
    (j₁ j₂ : Fin n) :
    (cyclicCycleBundle m hm n ℓ).Adj (⟨m - 1, by omega⟩, j₁) (⟨0, by omega⟩, j₂) ↔
      ∃ j' : ℤ, (j' = -1 ∨ j' = 0 ∨ j' = 1) ∧
        (j₂ : ℤ) = ((j₁ : ℤ) + j' + ℓ) % (n : ℤ) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt j₁.pos) with hn1 | hn2
  · subst hn1
    have hj : j₂ = cycleShiftIso 1 ℓ j₁ := Subsingleton.elim _ _
    refine ⟨fun _ ↦ ⟨0, Or.inr (Or.inl rfl), by
        have h0 : j₂.val = 0 := by omega
        rw [h0]; simp [Int.emod_one]⟩,
      fun _ ↦ by
        rw [cyclicCycleBundle_def, cycleStrongBundle_adj_iff_path_or_seam]
        exact Or.inr (Or.inl ⟨by dsimp; omega, rfl, Or.inl hj⟩)⟩
  · rw [cyclicCycleBundle_def, cycleStrongBundle_adj_iff_path_or_seam hm]
    have hno_path : ¬ (pathGraph m ⊠ cycleGraph n).Adj (⟨m - 1, by omega⟩, j₁)
        (⟨0, by omega⟩, j₂) := fun hpath ↦ by
      rw [strongProd_adj] at hpath
      rcases hpath.2.1 with heq | hadj
      · have h0 : m - 1 = 0 := congrArg Fin.val heq; omega
      · rw [pathGraph_adj] at hadj; dsimp at hadj; omega
    have hno_rev : ¬ ((⟨m - 1, by omega⟩ : Fin m).val = 0 ∧
        (⟨0, by omega⟩ : Fin m).val + 1 = m ∧
        (j₂ = (cycleShiftIso n ℓ).symm j₁ ∨
          (cycleGraph n).Adj ((cycleShiftIso n ℓ).symm j₁) j₂)) := by
      rintro ⟨h0, _⟩; dsimp at h0; omega
    have hm1 : (⟨m - 1, by omega⟩ : Fin m).val + 1 = m := by dsimp; omega
    simp only [hno_path, hno_rev, hm1, true_and, false_or, or_false]
    have hshift : (cycleShiftIso n ℓ j₁ : ℤ) = ((j₁ : ℤ) + ℓ) % (n : ℤ) := by
      rw [cycleShiftIso_def]; exact coe_cycleShiftFun n ℓ j₁
    constructor
    · rintro (heq | hadj)
      · exact ⟨0, Or.inr (Or.inl rfl), by rw [heq, add_zero, hshift]⟩
      · obtain ⟨j', hj', hj2⟩ := (cycleGraph_adj_iff_exists_shift hn2).mp hadj
        exact ⟨j', hj'.imp id Or.inr, by rw [hj2, hshift, Int.emod_add_emod, add_right_comm]⟩
    · rintro ⟨j', rfl | rfl | rfl, hj2⟩
      · right; refine (cycleGraph_adj_iff_exists_shift hn2).mpr ⟨-1, Or.inl rfl, ?_⟩
        rw [hshift, Int.emod_add_emod, add_right_comm]; exact hj2
      · left; exact Fin.ext (by rw [← Int.ofNat_inj, hj2, add_zero, hshift])
      · right; refine (cycleGraph_adj_iff_exists_shift hn2).mpr ⟨1, Or.inr rfl, ?_⟩
        rw [hshift, Int.emod_add_emod, add_right_comm]; exact hj2

/-- Exact decomposition of adjacency in `cyclicCycleBundle m hm n ℓ` into spanning-product edges
and forward or backward seam shifts between fibers `m - 1` and `0`. -/
theorem cyclicCycleBundle_adj_iff_path_or_seam {m : ℕ} (hm : 3 ≤ m) {n : ℕ} (ℓ : ℤ)
    {v w : Fin m × Fin n} :
    (cyclicCycleBundle m hm n ℓ).Adj v w ↔
      (pathGraph m ⊠ cycleGraph n).Adj v w ∨
      (v.1.val + 1 = m ∧ w.1.val = 0 ∧ ∃ j' : ℤ,
        (j' = -1 ∨ j' = 0 ∨ j' = 1) ∧ (w.2 : ℤ) = ((v.2 : ℤ) + j' + ℓ) % (n : ℤ)) ∨
      (v.1.val = 0 ∧ w.1.val + 1 = m ∧ ∃ j' : ℤ,
        (j' = -1 ∨ j' = 0 ∨ j' = 1) ∧ (v.2 : ℤ) = ((w.2 : ℤ) + j' + ℓ) % (n : ℤ)) := by
  have hf : ∀ (hv : v.1.val + 1 = m) (hw : w.1.val = 0),
      (cyclicCycleBundle m hm n ℓ).Adj v w ↔ ∃ j' : ℤ,
        (j' = -1 ∨ j' = 0 ∨ j' = 1) ∧ (w.2 : ℤ) = ((v.2 : ℤ) + j' + ℓ) % (n : ℤ) := fun hv hw ↦ by
    have hv' : v = (⟨m - 1, by omega⟩, v.2) := Prod.ext (Fin.ext (by dsimp; omega)) rfl
    have hw' : w = (⟨0, by omega⟩, w.2) := Prod.ext (Fin.ext hw) rfl
    have h := cyclicCycleBundle_seam_adj_iff hm ℓ v.2 w.2; rwa [← hv', ← hw'] at h
  have hr : ∀ (hv : v.1.val = 0) (hw : w.1.val + 1 = m),
      (cyclicCycleBundle m hm n ℓ).Adj v w ↔ ∃ j' : ℤ,
        (j' = -1 ∨ j' = 0 ∨ j' = 1) ∧ (v.2 : ℤ) = ((w.2 : ℤ) + j' + ℓ) % (n : ℤ) := fun hv hw ↦ by
    have hv' : v = (⟨0, by omega⟩, v.2) := Prod.ext (Fin.ext hv) rfl
    have hw' : w = (⟨m - 1, by omega⟩, w.2) := Prod.ext (Fin.ext (by dsimp; omega)) rfl
    have h := cyclicCycleBundle_seam_adj_iff hm ℓ w.2 v.2; rwa [← hw', ← hv', adj_comm] at h
  constructor
  · intro hadj; have hadj' := hadj
    rw [cyclicCycleBundle_def, cycleStrongBundle_adj_iff_path_or_seam hm] at hadj'
    rcases hadj' with hpath | ⟨hv, hw, _⟩ | ⟨hv, hw, _⟩
    · exact Or.inl hpath
    · exact Or.inr (Or.inl ⟨hv, hw, (hf hv hw).mp hadj⟩)
    · exact Or.inr (Or.inr ⟨hv, hw, (hr hv hw).mp hadj⟩)
  · rintro (hpath | ⟨hv, hw, hshift⟩ | ⟨hv, hw, hshift⟩)
    · exact pathGraph_strongProd_le_cyclicCycleBundle m hm n ℓ hpath
    · exact (hf hv hw).mpr hshift
    · exact (hr hv hw).mpr hshift

private lemma same_fiber_shift_two_edist_eq_two {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) (ℓ : ℤ)
    {v z : Fin m × Fin n} (hne : v ≠ z) (hnadj : ¬ (cyclicCycleBundle m hm n ℓ).Adj v z)
    (hfst : v.1 = z.1) {d : ℤ} (hd_lo : -2 ≤ d) (hd_hi : d ≤ 2)
    (hz2 : (z.2 : ℤ) = ((v.2 : ℤ) + d) % (n : ℤ)) :
    (pathGraph m ⊠ cycleGraph n).edist v z = 2 := by
  have hnpath : ¬ (pathGraph m ⊠ cycleGraph n).Adj v z :=
    fun h ↦ hnadj (pathGraph_strongProd_le_cyclicCycleBundle m hm n ℓ h)
  have hd0 : d ≠ 0 := fun h0 ↦ hne <| Prod.ext (Fin.ext (Fin.ext_iff.mp hfst)) (Fin.ext (by
    rw [h0, add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr v.2.isLt)] at hz2
    exact Int.ofNat_inj.mp hz2.symm))
  have hd1 : d ≠ 1 ∧ d ≠ -1 := ⟨fun h ↦ hnpath ((pathProd_cycle_adj_iff_exists_shifts hn).mpr
      ⟨0, 1, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by omega, by rw [hfst, add_zero],
        h ▸ hz2⟩),
    fun h ↦ hnpath ((pathProd_cycle_adj_iff_exists_shifts hn).mpr
      ⟨0, -1, Or.inr (Or.inl rfl), Or.inl rfl, by omega, by rw [hfst, add_zero], h ▸ hz2⟩)⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℤ, (s = -1 ∨ s = 1) ∧ d = 2 * s := by
    rcases (by omega : d = -2 ∨ d = 2) with rfl | rfl
    · exact ⟨-1, Or.inl rfl, rfl⟩
    · exact ⟨1, Or.inr rfl, rfl⟩
  refine edist_eq_two_iff.mpr ⟨hne, hnpath, (v.1, cycleShiftFun n s v.2),
    (pathGraph m ⊠ cycleGraph n).mem_commonNeighbors.mpr ⟨?_, ?_⟩⟩
  · exact (pathProd_cycle_adj_iff_exists_shifts hn).mpr
      ⟨0, s, Or.inr (Or.inl rfl), hs.imp id Or.inr, by rcases hs with rfl | rfl <;> omega,
        by rw [add_zero], coe_cycleShiftFun n s v.2⟩
  · exact ((pathProd_cycle_adj_iff_exists_shifts hn).mpr
      ⟨0, s, Or.inr (Or.inl rfl), hs.imp id Or.inr, by rcases hs with rfl | rfl <;> omega,
        by rw [hfst, add_zero], by
          rw [coe_cycleShiftFun, Int.emod_add_emod, hz2,
            show (v.2 : ℤ) + s + s = (v.2 : ℤ) + 2 * s by omega]⟩).symm

private lemma emod_add_add_emod (a b c d n : ℤ) :
    ((a + b) % n + c + d) % n = (a + (b + c) + d) % n := by
  rw [add_assoc ((a + b) % n) c d, Int.emod_add_emod, ← add_assoc, add_assoc a b c]

private lemma sum_three_bounds {a b : ℤ} (ha : a = -1 ∨ a = 0 ∨ a = 1)
    (hb : b = -1 ∨ b = 0 ∨ b = 1) :
    (-2 ≤ a + b ∧ a + b ≤ 2) ∧ (¬ (a + b = -2 ∨ a + b = 2) → a + b = -1 ∨ a + b = 0 ∨ a + b = 1) :=
  ⟨by rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> omega,
    fun _ ↦ by rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> omega⟩

private lemma edist_two_seam_forward_path {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) (ℓ : ℤ)
    {v w z : Fin m × Fin n} (hnadj : ¬ (cyclicCycleBundle m hm n ℓ).Adj v z)
    (hv1 : v.1.val + 1 = m) (hw1 : w.1.val = 0)
    {j₁ : ℤ} (hj₁ : j₁ = -1 ∨ j₁ = 0 ∨ j₁ = 1)
    (hw2 : (w.2 : ℤ) = ((v.2 : ℤ) + j₁ + ℓ) % (n : ℤ))
    (hwz : (pathGraph m ⊠ cycleGraph n).Adj w z) :
    ∃ j'' : ℤ, (-2 ≤ j'' ∧ j'' ≤ 2) ∧
      (z.2 : ℤ) = ((v.2 : ℤ) + j'' + ℓ) % (n : ℤ) ∧
      ((v.1.val + 1 = m ∧ z.1.val = 0 ∧ (j'' = -2 ∨ j'' = 2)) ∨
       (v.1.val + 1 = m ∧ z.1.val = 1)) := by
  obtain ⟨i₂, j₂, hi₂, hj₂, _, hz1, hz2⟩ := pathProd_cycle_adj_exists_shifts hn hwz
  have hmod : (z.2 : ℤ) = ((v.2 : ℤ) + (j₁ + j₂) + ℓ) % (n : ℤ) := by
    rw [hz2, hw2, add_assoc (v.2 : ℤ) j₁ ℓ, Int.emod_add_emod]; congr 1; omega
  have hb := sum_three_bounds hj₁ hj₂
  refine ⟨j₁ + j₂, hb.1, hmod, ?_⟩
  rcases (by rcases hi₂ with rfl | rfl | rfl <;> omega : z.1.val = 0 ∨ z.1.val = 1) with hz0 | hz1'
  · refine Or.inl ⟨hv1, hz0, ?_⟩; by_contra hnot
    exact hnadj ((cyclicCycleBundle_adj_iff_path_or_seam hm ℓ).mpr
      (Or.inr (Or.inl ⟨hv1, hz0, j₁ + j₂, hb.2 hnot, hmod⟩)))
  · exact Or.inr ⟨hv1, hz1'⟩

private lemma edist_two_path_seam_forward {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) (ℓ : ℤ)
    {v w z : Fin m × Fin n} (hnadj : ¬ (cyclicCycleBundle m hm n ℓ).Adj v z)
    (hvw : (pathGraph m ⊠ cycleGraph n).Adj v w)
    (hw1 : w.1.val + 1 = m) (hz1 : z.1.val = 0)
    {j₂ : ℤ} (hj₂ : j₂ = -1 ∨ j₂ = 0 ∨ j₂ = 1)
    (hz2 : (z.2 : ℤ) = ((w.2 : ℤ) + j₂ + ℓ) % (n : ℤ)) :
    ∃ j'' : ℤ, (-2 ≤ j'' ∧ j'' ≤ 2) ∧
      (z.2 : ℤ) = ((v.2 : ℤ) + j'' + ℓ) % (n : ℤ) ∧
      ((v.1.val + 1 = m ∧ z.1.val = 0 ∧ (j'' = -2 ∨ j'' = 2)) ∨
       (v.1.val + 2 = m ∧ z.1.val = 0)) := by
  obtain ⟨i₁, j₁, hi₁, hj₁, _, hw1', hw2⟩ := pathProd_cycle_adj_exists_shifts hn hvw
  have hmod : (z.2 : ℤ) = ((v.2 : ℤ) + (j₁ + j₂) + ℓ) % (n : ℤ) := by
    rw [hz2, hw2, emod_add_add_emod]
  have hb := sum_three_bounds hj₁ hj₂
  refine ⟨j₁ + j₂, hb.1, hmod, ?_⟩
  have hvlt : v.1.val < m := v.1.isLt
  rcases (by rcases hi₁ with rfl | rfl | rfl <;> omega :
      v.1.val + 1 = m ∨ v.1.val + 2 = m) with hv1 | hv2
  · refine Or.inl ⟨hv1, hz1, ?_⟩; by_contra hnot
    exact hnadj ((cyclicCycleBundle_adj_iff_path_or_seam hm ℓ).mpr
      (Or.inr (Or.inl ⟨hv1, hz1, j₁ + j₂, hb.2 hnot, hmod⟩)))
  · exact Or.inr ⟨hv2, hz1⟩

private lemma emod_cancel_shift {n : ℕ} {a b c d ℓ w : ℤ}
    (hb : 0 ≤ b) (hbn : b < (n : ℤ))
    (ha : w = (a + c + ℓ) % (n : ℤ)) (hb' : w = (b + d + ℓ) % (n : ℤ)) :
    b = (a + (c - d)) % (n : ℤ) := by
  have h1 : ((a + c + ℓ) - (d + ℓ)) % (n : ℤ) = ((b + d + ℓ) - (d + ℓ)) % (n : ℤ) := by
    rw [Int.sub_emod, ha.symm.trans hb', ← Int.sub_emod]
  rw [show (a + c + ℓ) - (d + ℓ) = a + (c - d) by omega,
      show (b + d + ℓ) - (d + ℓ) = b by omega, Int.emod_eq_of_lt hb hbn] at h1
  exact h1.symm

private lemma emod_diff_of_same_base {n : ℕ} {a b w c d ℓ : ℤ}
    (ha : a = (w + c + ℓ) % (n : ℤ)) (hb : b = (w + d + ℓ) % (n : ℤ)) :
    b = (a + (d - c)) % (n : ℤ) := by
  rw [ha, Int.emod_add_emod, show w + c + ℓ + (d - c) = w + d + ℓ by omega, ← hb]

private lemma diff_three_bounds {a b : ℤ} (ha : a = -1 ∨ a = 0 ∨ a = 1)
    (hb : b = -1 ∨ b = 0 ∨ b = 1) : -2 ≤ a - b ∧ a - b ≤ 2 := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> omega

/-- Case decomposition for distance-`2` pairs in `cyclicCycleBundle m hm n ℓ` (`3 ≤ m`, `2 ≤ n`):
either `(v, z)` already has distance `2` in `pathGraph m ⊠ cycleGraph n`, or up to swapping
`v` and `z` into `(a, b)` they satisfy one of the three seam distance-`2` configurations between
fibers `m - 1`, `m - 2`, `0`, and `1`. -/
theorem cyclicCycleBundle_edist_eq_two_cases {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) (ℓ : ℤ)
    {v z : Fin m × Fin n} (hd : (cyclicCycleBundle m hm n ℓ).edist v z = 2) :
    (pathGraph m ⊠ cycleGraph n).edist v z = 2 ∨
      ∃ a b : Fin m × Fin n, ((a = v ∧ b = z) ∨ (a = z ∧ b = v)) ∧
        ∃ j'' : ℤ, (-2 ≤ j'' ∧ j'' ≤ 2) ∧
          (b.2 : ℤ) = ((a.2 : ℤ) + j'' + ℓ) % (n : ℤ) ∧
          ((a.1.val + 1 = m ∧ b.1.val = 0 ∧ (j'' = -2 ∨ j'' = 2)) ∨
           (a.1.val + 1 = m ∧ b.1.val = 1) ∨
           (a.1.val + 2 = m ∧ b.1.val = 0)) := by
  obtain ⟨hne, hnadj, w, hw⟩ := edist_eq_two_iff.mp hd
  rw [mem_commonNeighbors] at hw
  have hvw := (cyclicCycleBundle_adj_iff_path_or_seam hm ℓ).mp hw.1
  have hwz := (cyclicCycleBundle_adj_iff_path_or_seam hm ℓ).mp hw.2.symm
  have hnpath : ¬ (pathGraph m ⊠ cycleGraph n).Adj v z :=
    fun h ↦ hnadj (pathGraph_strongProd_le_cyclicCycleBundle m hm n ℓ h)
  rcases hvw with hvw_p | ⟨hv1, hw1, j₁, hj₁, hw2⟩ | ⟨hv1, hw1, j₁, hj₁, hv2⟩
  · rcases hwz with hwz_p | ⟨hw1', hz1, j₂, hj₂, hz2⟩ | ⟨hw1', hz1, j₂, hj₂, hw2'⟩
    · exact Or.inl <| edist_eq_two_iff.mpr
        ⟨hne, hnpath, ⟨w, (pathGraph m ⊠ cycleGraph n).mem_commonNeighbors.mpr ⟨hvw_p, hwz_p.symm⟩⟩⟩
    · obtain ⟨j'', hj'', hmod, hpos⟩ :=
        edist_two_path_seam_forward hm hn ℓ hnadj hvw_p hw1' hz1 hj₂ hz2
      exact Or.inr ⟨v, z, Or.inl ⟨rfl, rfl⟩, j'', hj'', hmod,
        hpos.elim Or.inl (fun h3 ↦ Or.inr (Or.inr h3))⟩
    · obtain ⟨j'', hj'', hmod, hpos⟩ :=
        edist_two_seam_forward_path hm hn ℓ (fun h ↦ hnadj h.symm) hz1 hw1' hj₂ hw2' hvw_p.symm
      exact Or.inr ⟨z, v, Or.inr ⟨rfl, rfl⟩, j'', hj'', hmod,
        hpos.elim Or.inl (fun h2 ↦ Or.inr (Or.inl h2))⟩
  · rcases hwz with hwz_p | ⟨hw1', _⟩ | ⟨hw1', hz1, j₂, hj₂, hw2'⟩
    · obtain ⟨j'', hj'', hmod, hpos⟩ :=
        edist_two_seam_forward_path hm hn ℓ hnadj hv1 hw1 hj₁ hw2 hwz_p
      exact Or.inr ⟨v, z, Or.inl ⟨rfl, rfl⟩, j'', hj'', hmod,
        hpos.elim Or.inl (fun h2 ↦ Or.inr (Or.inl h2))⟩
    · omega
    · have hb := diff_three_bounds hj₁ hj₂
      exact Or.inl (same_fiber_shift_two_edist_eq_two hm hn ℓ hne hnadj (Fin.ext (by omega))
        hb.1 hb.2 (emod_cancel_shift (Nat.cast_nonneg _) (Nat.cast_lt.mpr z.2.isLt) hw2 hw2'))
  · rcases hwz with hwz_p | ⟨hw1', hz1, j₂, hj₂, hz2⟩ | ⟨hw1', _⟩
    · obtain ⟨j'', hj'', hmod, hpos⟩ :=
        edist_two_path_seam_forward hm hn ℓ (fun h ↦ hnadj h.symm) hwz_p.symm hw1 hv1 hj₁ hv2
      exact Or.inr ⟨z, v, Or.inr ⟨rfl, rfl⟩, j'', hj'', hmod,
        hpos.elim Or.inl (fun h3 ↦ Or.inr (Or.inr h3))⟩
    · have hb := diff_three_bounds hj₂ hj₁
      exact Or.inl (same_fiber_shift_two_edist_eq_two hm hn ℓ hne hnadj (Fin.ext (by omega))
        hb.1 hb.2 (emod_diff_of_same_base hv2 hz2))
    · omega

end CoordinateShifts

end Papers.arxiv_2411_18992
