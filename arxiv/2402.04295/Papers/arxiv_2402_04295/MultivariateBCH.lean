module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Constructions of Abelian Codes multiplying dimension of
   cyclic codes", arXiv:2402.04295 (v1), https://arxiv.org/abs/2402.04295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04295.HypermatrixGeneral
public import Papers.arxiv_2402_04295.BCHDefinitions

/-!
# Multivariate BCH Codes and General $s$-Variate Proposition 4.7

This module formalizes $s$-variate BCH codes (Definition 3.7),
the full $s$-variate Proposition 4.7, and exact $s = 1$
and $s = 2$ bridges to `bchDefiningSet1D`, `bchSlice2D`, `bchConsecSet2D`, `bchDefiningSet2D`, and
`bchCode2D`:

* `bchSliceMD`, `bchConsecSetMD`, `bchDefiningSetMD`, `bchCodeMD`.
* `strongApparentDistHypermatrix_single_coord_consec` and
  `multivariate_bchCode_singleton_of_eq_sub_one` (Multivariate Proposition 4.7).
* Exact $s = 1, 2$ bridges: `bchConsecSetMD_fin1_eq_bchConsecSet1D`,
  `bchDefiningSetMD_fin1_eq_bchDefiningSet1D`, `bchSliceMD_fin2_eq_bchSlice2D`,
  `bchConsecSetMD_fin2_eq_bchConsecSet2D`, `bchDefiningSetMD_fin2_eq_bchDefiningSet2D`, and
  `map_bchCodeMD_fin2_eq_bchCode2D`.

## Source correspondence

* `main.tex` (`arXiv:2402.04295v1`):
  * Section 3 (`\label{codigo bch multivariable}`, lines 206–214): multivariate BCH codes
    $B_q(\hat\alpha, \gamma, \delta, b)$.
  * Section 4 (`\label{multiplicar dimension una cara}`, lines 288–298): Proposition 4.7 in full
    $s$-variate generality.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2402_04295

/-! ### Multivariate BCH codes (Definition 3.7) and Proposition 4.7 -/

section MultivariateBCHAndProp47

section BCHDefs

variable {s : ℕ}

/-- The $s$-variate hypercolumn slice $I(k, \overline{m})$ (Definition 3.7). -/
def bchSliceMD (r : Fin s → ℕ) [∀ j, NeZero (r j)] (k : Fin s) (m : ℕ) :
    Finset (∀ j, ZMod (r j)) := Finset.univ.filter (fun x ↦ x k = (m : ZMod (r k)))

theorem bchSliceMD_def (r : Fin s → ℕ) [∀ j, NeZero (r j)] (k : Fin s) (m : ℕ) :
    bchSliceMD r k m = Finset.univ.filter (fun x ↦ x k = (m : ZMod (r k))) := (rfl)

@[simp, grind =] theorem mem_bchSliceMD_iff {r : Fin s → ℕ} [∀ j, NeZero (r j)]
    {k : Fin s} {m : ℕ} {x : ∀ j, ZMod (r j)} :
    x ∈ bchSliceMD r k m ↔ x k = (m : ZMod (r k)) := by simp [bchSliceMD_def]

/-- Union of consecutive hypercolumn slices
$\bigcup_{k \in \gamma} \bigcup_{l = 0}^{\delta_k - 2} I(k, \overline{b_k + l})$. -/
def bchConsecSetMD (r : Fin s → ℕ) [∀ j, NeZero (r j)]
    (γ : Finset (Fin s)) (δ b : Fin s → ℕ) : Finset (∀ j, ZMod (r j)) :=
  γ.biUnion fun k ↦ (Finset.range (δ k - 1)).biUnion fun l ↦ bchSliceMD r k (b k + l)

theorem bchConsecSetMD_def (r : Fin s → ℕ) [∀ j, NeZero (r j)]
    (γ : Finset (Fin s)) (δ b : Fin s → ℕ) : bchConsecSetMD r γ δ b =
      γ.biUnion fun k ↦ (Finset.range (δ k - 1)).biUnion fun l ↦ bchSliceMD r k (b k + l) :=
  (rfl)

theorem mem_bchConsecSetMD_iff {r : Fin s → ℕ} [∀ j, NeZero (r j)]
    {γ : Finset (Fin s)} {δ b : Fin s → ℕ} {x : ∀ j, ZMod (r j)} :
    x ∈ bchConsecSetMD r γ δ b ↔ ∃ k ∈ γ, x k ∈ bchConsecSet1D (r k) (b k) (δ k) := by
  simp [bchConsecSetMD_def, bchConsecSet1D_def, eq_comm]

/-- The defining set of an $s$-variate BCH code (Definition 3.7). -/
noncomputable def bchDefiningSetMD (q : ℕ) (r : Fin s → ℕ) [∀ j, NeZero (r j)]
    (γ : Finset (Fin s)) (δ b : Fin s → ℕ) : Finset (∀ j, ZMod (r j)) :=
  (bchConsecSetMD r γ δ b).biUnion (qOrbitMD q)

theorem bchDefiningSetMD_def (q : ℕ) (r : Fin s → ℕ) [∀ j, NeZero (r j)]
    (γ : Finset (Fin s)) (δ b : Fin s → ℕ) :
    bchDefiningSetMD q r γ δ b = (bchConsecSetMD r γ δ b).biUnion (qOrbitMD q) := (rfl)

theorem bchConsecSetMD_subset_bchDefiningSetMD (q : ℕ) (r : Fin s → ℕ) [∀ j, NeZero (r j)]
    (γ : Finset (Fin s)) (δ b : Fin s → ℕ) :
    bchConsecSetMD r γ δ b ⊆ bchDefiningSetMD q r γ δ b :=
  fun x hx ↦ Finset.mem_biUnion.mpr ⟨x, hx, self_mem_qOrbitMD q x⟩

theorem isQOrbitClosedMD_bchDefiningSetMD (q : ℕ) (r : Fin s → ℕ) [∀ j, NeZero (r j)]
    (γ : Finset (Fin s)) (δ b : Fin s → ℕ) : IsQOrbitClosedMD q (bchDefiningSetMD q r γ δ b) := by
  rw [isQOrbitClosedMD_iff_mul_mem]; intro x hx
  rw [bchDefiningSetMD_def, Finset.mem_biUnion] at hx ⊢
  rcases hx with ⟨c, hc, hxc⟩; rcases mem_qOrbitMD_iff.mp hxc with ⟨i, rfl⟩
  exact ⟨c, hc, mem_qOrbitMD_iff.mpr ⟨i + 1, by ext j; rw [pow_succ, mul_assoc]⟩⟩

/-- The $s$-variate BCH code $B_q(\hat\alpha, \gamma, \delta, b)$ (Definition 3.7). -/
noncomputable def bchCodeMD (F : Type*) {L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    (r : Fin s → ℕ) [∀ j, NeZero (r j)] (α : Fin s → L) (γ : Finset (Fin s)) (δ b : Fin s → ℕ) :
    MultivariateAbelianCode F r :=
  codeOfDefiningSetMD F α (bchDefiningSetMD (Fintype.card F) r γ δ b)

theorem bchCodeMD_def (F : Type*) {L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    (r : Fin s → ℕ) [∀ j, NeZero (r j)] (α : Fin s → L) (γ : Finset (Fin s)) (δ b : Fin s → ℕ) :
    bchCodeMD F r α γ δ b =
      codeOfDefiningSetMD F α (bchDefiningSetMD (Fintype.card F) r γ δ b) := (rfl)

end BCHDefs

private lemma card_bchConsecSet1D_md {r b δ : ℕ} (hδ : δ - 1 ≤ r) :
    (bchConsecSet1D r b δ).card = δ - 1 := by
  rw [bchConsecSet1D_def, Finset.card_image_of_injOn, Finset.card_range]
  intro l₁ hl₁ l₂ hl₂ h12; rw [Finset.mem_coe, Finset.mem_range] at hl₁ hl₂
  have hval := congr_arg ZMod.val (add_left_cancel (by push_cast at h12; exact h12 :
    (b : ZMod r) + (l₁ : ZMod r) = (b : ZMod r) + (l₂ : ZMod r)))
  rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le hl₁ hδ),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le hl₂ hδ)] at hval

private lemma last_not_mem_bchConsecSet1D {r b δ : ℕ} (h1 : 1 ≤ δ) (hle : δ ≤ r) :
    ((b : ZMod r) + ((δ - 1 : ℕ) : ZMod r)) ∉ bchConsecSet1D r b δ := by
  rw [bchConsecSet1D_def, Finset.mem_image]; rintro ⟨l, hl, hEq⟩
  rw [Finset.mem_range] at hl
  have hval := congr_arg ZMod.val (add_left_cancel (by push_cast at hEq; exact hEq :
    (b : ZMod r) + (l : ZMod r) = (b : ZMod r) + ((δ - 1 : ℕ) : ZMod r)))
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval; omega

private lemma single_coord_k_props {n : ℕ} {r : Fin (n + 1) → ℕ} [∀ j, NeZero (r j)]
    (k : Fin (n + 1)) (b_k δ_k : ℕ) (h1 : 1 ≤ δ_k) (hle : δ_k ≤ r k) :
    let D : Finset (∀ j, ZMod (r j)) :=
      Finset.univ.filter fun x ↦ x k ∈ bchConsecSet1D (r k) b_k δ_k
    let M := affordedHypermatrixMD ℕ D
    epsHypermatrixMD M k = 1 ∧ maxConsecZeroHypercolMD M k = δ_k - 1 := by
  intro D M
  have hcol_iff (c : ZMod (r k)) :
      hypercolumnMD M k c = 0 ↔ c ∈ bchConsecSet1D (r k) b_k δ_k := by
    refine ⟨fun h0 ↦ ?_, fun hc ↦ _root_.funext fun y ↦ by simp [M, D, hc]⟩
    have := congr_fun h0 0
    simp only [M, D, hypercolumnMD_apply, affordedHypermatrixMD_apply, Pi.zero_apply,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.insertNth_apply_same] at this
    by_contra hnot; simp [hnot] at this
  have hc₀ := last_not_mem_bchConsecSet1D (r := r k) (b := b_k) h1 hle
  set c₀ : ZMod (r k) := (b_k : ZMod (r k)) + ((δ_k - 1 : ℕ) : ZMod (r k))
  have heps : epsHypermatrixMD M k = 1 := le_antisymm
    (by
      rw [epsHypermatrixMD_def]
      exact Finset.sup_le fun c _ ↦ by
        by_cases hc : c ∈ bchConsecSet1D (r k) b_k δ_k
        · rw [(hcol_iff c).mpr hc, strongApparentDistHypermatrix_zero]; exact Nat.zero_le 1
        · exact (strongApparentDistHypermatrix_eq_one_of_forall_ne_zero fun y ↦ by
            dsimp only [M, D]; rw [hypercolumnMD_apply, affordedHypermatrixMD_apply]
            simp [hc]).le)
    (by
      rw [epsHypermatrixMD_def]
      exact le_trans
        (strongApparentDistHypermatrix_eq_one_of_forall_ne_zero fun y ↦ by
          dsimp only [M, D]; rw [hypercolumnMD_apply, affordedHypermatrixMD_apply]
          simp [hc₀]).ge
        (Finset.le_sup (f := fun c ↦ strongApparentDistHypermatrix (hypercolumnMD M k c))
          (Finset.mem_univ c₀)))
  have hv_ne : hypercolumnMD M k ≠ 0 := fun h0 ↦ hc₀ ((hcol_iff c₀).mp (congr_fun h0 c₀))
  have hmax : maxConsecZeroHypercolMD M k = δ_k - 1 := le_antisymm
    (by
      rw [maxConsecZeroHypercolMD_def]
      exact Finset.sup_le fun c _ ↦ by
        rw [← card_consecZeroIndices1D _ c,
          ← card_bchConsecSet1D_md (r := r k) (b := b_k) (by omega)]
        refine Finset.card_le_card fun x hx ↦ ?_
        rw [consecZeroIndices1D_def, Finset.mem_image] at hx; rcases hx with ⟨j, hj, rfl⟩
        exact (hcol_iff _).mp (apply_add_eq_zero_of_lt_consecZeroLen1D (Finset.mem_range.mp hj)))
    (by
      rw [maxConsecZeroHypercolMD_def]
      exact le_trans (le_consecZeroLen1D_of_forall_lt hv_ne fun l hl ↦ (hcol_iff _).mpr <| by
          rw [bchConsecSet1D_def, Finset.mem_image]; exact ⟨l, Finset.mem_range.mpr hl, by
            push_cast; rfl⟩)
        (Finset.le_sup (f := fun c ↦ consecZeroLen1D (hypercolumnMD M k) c)
          (Finset.mem_univ (b_k : ZMod (r k)))))
  exact ⟨heps, hmax⟩

/-- Strong apparent distance of a single-coordinate consecutive BCH slice set equals $\delta_k$
whenever $1 \le \delta_k \le r_k$. -/
theorem strongApparentDistHypermatrix_single_coord_consec :
    ∀ {n : ℕ} {r : Fin (n + 1) → ℕ} [∀ j, NeZero (r j)]
      (k : Fin (n + 1)) (b_k δ_k : ℕ), 1 ≤ δ_k → δ_k ≤ r k →
      strongApparentDistHypermatrix
        (affordedHypermatrixMD ℕ
          (Finset.univ.filter fun x : ∀ j : Fin (n + 1), ZMod (r j) ↦
            x k ∈ bchConsecSet1D (r k) b_k δ_k)) = δ_k
  | n, r, _, k, b_k, δ_k, h1, hle => by
    set D : Finset (∀ j : Fin (n + 1), ZMod (r j)) :=
      Finset.univ.filter fun x ↦ x k ∈ bchConsecSet1D (r k) b_k δ_k
    set M := affordedHypermatrixMD ℕ D
    have hcoord (j : Fin (n + 1)) :
        epsHypermatrixMD M j * (maxConsecZeroHypercolMD M j + 1) = δ_k := by
      by_cases hjk : j = k
      · subst hjk; obtain ⟨heps, hmax⟩ := single_coord_k_props j b_k δ_k h1 hle
        rw [heps, hmax]; omega
      · cases n with
        | zero => exact absurd (Fin.eq_of_val_eq (by omega)) hjk
        | succ m =>
          rcases Fin.exists_succAbove_eq (Ne.symm hjk) with ⟨k', rfl⟩
          have hcol_sd (c : ZMod (r j)) :
              strongApparentDistHypermatrix (hypercolumnMD M j c) = δ_k := by
            have hcol_eq : hypercolumnMD M j c = affordedHypermatrixMD ℕ
                (Finset.univ.filter fun y : ∀ i : Fin (m + 1), ZMod (r (j.succAbove i)) ↦
                  y k' ∈ bchConsecSet1D (r (j.succAbove k')) b_k δ_k) := by ext y; simp [M, D]
            rw [hcol_eq]; exact strongApparentDistHypermatrix_single_coord_consec k' b_k δ_k h1 hle
          have heps : epsHypermatrixMD M j = δ_k := le_antisymm
            (by rw [epsHypermatrixMD_def]; exact Finset.sup_le fun c _ ↦ (hcol_sd c).le)
            (by
              rw [epsHypermatrixMD_def]
              exact le_trans (hcol_sd 0).ge (Finset.le_sup
                (f := fun c ↦ strongApparentDistHypermatrix (hypercolumnMD M j c))
                (Finset.mem_univ 0)))
          have hmax : maxConsecZeroHypercolMD M j = 0 := Nat.eq_zero_of_le_zero <| by
            rw [maxConsecZeroHypercolMD_def]
            exact Finset.sup_le fun c _ ↦ (consecZeroLen1D_eq_zero_of_ne_zero fun h0 ↦ by
              have := hcol_sd c; rw [h0, strongApparentDistHypermatrix_zero] at this; omega).le
          rw [heps, hmax, zero_add, mul_one]
    rw [strongApparentDistHypermatrix_succ]
    refine le_antisymm (Finset.sup_le fun j _ ↦ (hcoord j).le)
      (le_trans (hcoord k).ge (Finset.le_sup
        (f := fun j ↦ epsHypermatrixMD M j * (maxConsecZeroHypercolMD M j + 1))
        (Finset.mem_univ k)))

/-- **Proposition 4.7 (`\label{multiplicar dimension una cara}`, lines 288–298)**:
for any $s$-variate BCH code $C = B_q(\hat\alpha, \{k\}, \{\delta_k\}, \{b_k\})$ with
$r_k = q - 1$ and $1 \le \delta_k \le r_k$, its defining set is
$\{\mathbf{x} \mid x_k \in \{\overline{b_k}, \dots, \overline{b_k + \delta_k - 2}\}\}$,
its strong apparent distance at $\hat\alpha$ is $\delta_k$, and its dimension is
$(r_k - \delta_k + 1) \prod_{j \ne k} r_j$. -/
theorem multivariate_bchCode_singleton_of_eq_sub_one
    {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {s : ℕ} {r : Fin s → ℕ} [∀ j, NeZero (r j)] {k : Fin s} {α : Fin s → L}
    (hα : IsMultivariatePrimitiveRoot r α)
    (hcop : ∀ j, Nat.Coprime (r j) (Fintype.card F))
    (hrk : r k = Fintype.card F - 1)
    (δ b : Fin s → ℕ) (hδ_pos : 1 ≤ δ k) (hδ_le : δ k ≤ r k) :
    let C := bchCodeMD F r α {k} δ b
    definingSetMD α C =
        Finset.univ.filter (fun x : ∀ j : Fin s, ZMod (r j) ↦
          x k ∈ bchConsecSet1D (r k) (b k) (δ k)) ∧
      strongApparentDistCodeAtMD α C = δ k ∧
      Module.finrank F C =
        (r k - δ k + 1) * ∏ j ∈ (Finset.univ : Finset (Fin s)).erase k, r j := by
  cases s with
  | zero => exact Fin.elim0 k
  | succ n =>
    dsimp only; set q := Fintype.card F
    set D : Finset (∀ j : Fin (n + 1), ZMod (r j)) :=
      Finset.univ.filter (fun x ↦ x k ∈ bchConsecSet1D (r k) (b k) (δ k))
    have hq_mod : (q : ZMod (r k)) = 1 := by
      have hq_eq : q = r k + 1 := by have := Fintype.one_lt_card (α := F); omega
      rw [hq_eq, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
    have hconsec : bchConsecSetMD r {k} δ b = D := by
      ext x; rw [mem_bchConsecSetMD_iff]; simp [D]
    have hD_closed : IsQOrbitClosedMD q D := (isQOrbitClosedMD_iff_mul_mem _ _).mpr fun x hx ↦ by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; rwa [hq_mod, mul_one]
    have hbchD : bchDefiningSetMD q r {k} δ b = D :=
      Finset.Subset.antisymm (fun x hx ↦ by
        rw [bchDefiningSetMD_def, hconsec, Finset.mem_biUnion] at hx
        rcases hx with ⟨c, hc, hxc⟩; exact ((isQOrbitClosedMD_def _ _).mp hD_closed c hc) hxc)
        (hconsec ▸ bchConsecSetMD_subset_bchDefiningSetMD q r {k} δ b)
    have hdef : definingSetMD α (bchCodeMD F r α {k} δ b) = D := by
      rw [bchCodeMD_def, hbchD, definingSetMD_codeOfDefiningSetMD hα hcop hD_closed]
    have hc₀ := last_not_mem_bchConsecSet1D (r := r k) (b := b k) hδ_pos hδ_le
    set c₀ : ZMod (r k) := (b k : ZMod (r k)) + ((δ k - 1 : ℕ) : ZMod (r k))
    have hD_ne : D ≠ Finset.univ := fun huniv ↦ hc₀ <| by
      have hmem : k.insertNth c₀ 0 ∈ D := huniv ▸ Finset.mem_univ _
      simpa [D] using hmem
    have hsdM := strongApparentDistHypermatrix_single_coord_consec k (b k) (δ k) hδ_pos hδ_le
    have hmax := (single_coord_k_props k (b k) (δ k) hδ_pos hδ_le).2
    have hcol1 :
        strongApparentDistHypermatrix (hypercolumnMD (affordedHypermatrixMD ℕ D) k c₀) = 1 :=
      strongApparentDistHypermatrix_eq_one_of_forall_ne_zero fun y ↦ by simp [D, hc₀]
    have hsd_code : strongApparentDistCodeAtMD α (bchCodeMD F r α {k} δ b) = δ k := by
      rw [strongApparentDistCodeAtMD_eq_minStrongApparentDist hα hcop, hdef,
        minStrongApparentDistHypermatrix_eq_of_hypercolumn_eq_one hD_closed hD_ne
          (by rw [hsdM, hmax, hcol1]; omega) hcol1, hsdM]
    have hfin : Module.finrank F (bchCodeMD F r α {k} δ b) =
        (r k - δ k + 1) * ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase k, r j := by
      rw [(finrank_multivariateAbelianCode hα hcop _).1, hdef]
      let e := Equiv.piSplitAt k (fun j : Fin (n + 1) ↦ ZMod (r j))
      let S := (bchConsecSet1D (r k) (b k) (δ k))ᶜ
      have hcard_compl : Dᶜ.card =
          (S ×ˢ (Finset.univ : Finset (∀ j : {j : Fin (n + 1) // j ≠ k}, ZMod (r j)))).card :=
        Finset.card_bij (fun x _ ↦ e x)
          (fun x hx ↦ by
            simpa [D, S, e, Finset.mem_compl, Finset.mem_filter, Finset.mem_product] using hx)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun p hp ↦ ⟨e.symm p, by
            simpa [D, S, e, Finset.mem_compl, Finset.mem_filter, Finset.mem_product] using hp,
            e.apply_symm_apply p⟩)
      rw [hcard_compl, Finset.card_product, Finset.card_univ, Fintype.card_pi]
      have hS_card : S.card = r k - δ k + 1 := by
        rw [Finset.card_compl, ZMod.card, card_bchConsecSet1D_md (by omega : δ k - 1 ≤ r k)]; omega
      have hprod_rest : (∏ j : {j : Fin (n + 1) // j ≠ k}, Fintype.card (ZMod (r j))) =
          ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase k, r j := by
        simp_rw [ZMod.card]
        exact (Finset.prod_subtype ((Finset.univ : Finset (Fin (n + 1))).erase k)
          (fun j ↦ by simp) r).symm
      rw [hS_card, hprod_rest]
    exact ⟨hdef, hsd_code, hfin⟩

end MultivariateBCHAndProp47

/-! ### Exact $s = 1$ and $s = 2$ BCH bridges -/

section MultivariateBCHBridges

theorem bchConsecSetMD_fin1_eq_bchConsecSet1D {r : Fin 1 → ℕ} [∀ j, NeZero (r j)]
    (δ b : Fin 1 → ℕ) :
    (bchConsecSetMD r {0} δ b).image (fin1ZModAddEquiv r) =
      bchConsecSet1D (r 0) (b 0) (δ 0) := by
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_bchConsecSetMD_iff] at hx
    rcases hx with ⟨k, hk, hkx⟩
    rw [Finset.mem_singleton.mp hk] at hkx
    rw [fin1ZModAddEquiv_def]
    exact hkx
  · intro hy
    refine ⟨(fin1ZModAddEquiv r).symm y, ?_, (fin1ZModAddEquiv r).apply_symm_apply y⟩
    rw [mem_bchConsecSetMD_iff]
    exact ⟨0, Finset.mem_singleton_self 0, by simp [hy]⟩

theorem bchDefiningSetMD_fin1_eq_bchDefiningSet1D {r : Fin 1 → ℕ} [∀ j, NeZero (r j)]
    (q : ℕ) (δ b : Fin 1 → ℕ) :
    (bchDefiningSetMD q r {0} δ b).image (fin1ZModAddEquiv r) =
      bchDefiningSet1D q (r 0) (b 0) (δ 0) := by
  ext y
  rw [Finset.mem_image, bchDefiningSet1D_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [bchDefiningSetMD_def, Finset.mem_biUnion] at hx
    rcases hx with ⟨c, hc, hxc⟩
    refine ⟨fin1ZModAddEquiv r c, ?_, ?_⟩
    · rw [← bchConsecSetMD_fin1_eq_bchConsecSet1D δ b]
      exact Finset.mem_image_of_mem _ hc
    · rw [fin1ZModAddEquiv_def, ← qOrbitMD_fin1_eq q c]
      exact Finset.mem_image_of_mem _ hxc
  · rintro ⟨c₀, hc₀, hy⟩
    rw [← bchConsecSetMD_fin1_eq_bchConsecSet1D δ b, Finset.mem_image] at hc₀
    rcases hc₀ with ⟨c, hc, rfl⟩
    rw [fin1ZModAddEquiv_def, ← qOrbitMD_fin1_eq q c, Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨x, by rw [bchDefiningSetMD_def, Finset.mem_biUnion]; exact ⟨c, hc, hx⟩, rfl⟩

theorem bchSliceMD_fin2_eq_bchSlice2D {r : Fin 2 → ℕ} [∀ j, NeZero (r j)]
    (k : Fin 2) (m : ℕ) :
    (bchSliceMD r k m).image (fin2ZModAddEquiv r) = bchSlice2D (r 0) (r 1) k m := by
  fin_cases k
  · change (bchSliceMD r 0 m).image (fin2ZModAddEquiv r) = bchSlice2D (r 0) (r 1) 0 m
    ext ⟨i, j⟩
    rw [Finset.mem_image, mem_bchSlice2D_zero]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have h1 : x 0 = i := by simpa [fin2ZModAddEquiv_def] using congr_arg Prod.fst hxy
      rw [← h1]
      exact mem_bchSliceMD_iff.mp hx
    · intro hi
      refine ⟨(fin2ZModAddEquiv r).symm (i, j), mem_bchSliceMD_iff.mpr ?_,
        (fin2ZModAddEquiv r).apply_symm_apply (i, j)⟩
      simpa using hi
  · change (bchSliceMD r 1 m).image (fin2ZModAddEquiv r) = bchSlice2D (r 0) (r 1) 1 m
    ext ⟨i, j⟩
    rw [Finset.mem_image, mem_bchSlice2D_one]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have h2 : x 1 = j := by simpa [fin2ZModAddEquiv_def] using congr_arg Prod.snd hxy
      rw [← h2]
      exact mem_bchSliceMD_iff.mp hx
    · intro hj
      refine ⟨(fin2ZModAddEquiv r).symm (i, j), mem_bchSliceMD_iff.mpr ?_,
        (fin2ZModAddEquiv r).apply_symm_apply (i, j)⟩
      simpa using hj

theorem bchConsecSetMD_fin2_eq_bchConsecSet2D {r : Fin 2 → ℕ} [∀ j, NeZero (r j)]
    (γ : Finset (Fin 2)) (δ b : Fin 2 → ℕ) :
    (bchConsecSetMD r γ δ b).image (fin2ZModAddEquiv r) =
      bchConsecSet2D (r 0) (r 1) γ δ b := by
  ext p
  rw [Finset.mem_image, bchConsecSet2D_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [bchConsecSetMD_def, Finset.mem_biUnion] at hx
    rcases hx with ⟨k, hk, hlx⟩
    rw [Finset.mem_biUnion] at hlx
    rcases hlx with ⟨l, hl, hmem⟩
    refine ⟨k, hk, Finset.mem_biUnion.mpr ⟨l, hl, ?_⟩⟩
    rw [← bchSliceMD_fin2_eq_bchSlice2D k (b k + l)]
    exact Finset.mem_image_of_mem _ hmem
  · rintro ⟨k, hk, hlx⟩
    rw [Finset.mem_biUnion] at hlx
    rcases hlx with ⟨l, hl, hmem⟩
    rw [← bchSliceMD_fin2_eq_bchSlice2D k (b k + l), Finset.mem_image] at hmem
    rcases hmem with ⟨x, hx, rfl⟩
    exact ⟨x, by
      rw [bchConsecSetMD_def, Finset.mem_biUnion]
      exact ⟨k, hk, Finset.mem_biUnion.mpr ⟨l, hl, hx⟩⟩, rfl⟩

theorem bchDefiningSetMD_fin2_eq_bchDefiningSet2D {r : Fin 2 → ℕ} [∀ j, NeZero (r j)]
    (q : ℕ) (γ : Finset (Fin 2)) (δ b : Fin 2 → ℕ) :
    (bchDefiningSetMD q r γ δ b).image (fin2ZModAddEquiv r) =
      bchDefiningSet2D q (r 0) (r 1) γ δ b := by
  ext p
  rw [Finset.mem_image, bchDefiningSet2D_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [bchDefiningSetMD_def, Finset.mem_biUnion] at hx
    rcases hx with ⟨c, hc, hxc⟩
    refine ⟨fin2ZModAddEquiv r c, ?_, ?_⟩
    · rw [← bchConsecSetMD_fin2_eq_bchConsecSet2D γ δ b]
      exact Finset.mem_image_of_mem _ hc
    · rw [fin2ZModAddEquiv_def, ← qOrbitMD_fin2_eq q c]
      exact Finset.mem_image_of_mem _ hxc
  · rintro ⟨c₀, hc₀, hp⟩
    rw [← bchConsecSetMD_fin2_eq_bchConsecSet2D γ δ b, Finset.mem_image] at hc₀
    rcases hc₀ with ⟨c, hc, rfl⟩
    rw [fin2ZModAddEquiv_def, ← qOrbitMD_fin2_eq q c, Finset.mem_image] at hp
    rcases hp with ⟨x, hx, rfl⟩
    exact ⟨x, by rw [bchDefiningSetMD_def, Finset.mem_biUnion]; exact ⟨c, hc, hx⟩, rfl⟩

theorem map_bchCodeMD_fin2_eq_bchCode2D {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {r : Fin 2 → ℕ} [∀ j, NeZero (r j)]
    {α : Fin 2 → L} (hα₀ : (α 0) ^ (r 0) = 1) (hα₁ : (α 1) ^ (r 1) = 1)
    (γ : Finset (Fin 2)) (δ b : Fin 2 → ℕ) :
    (bchCodeMD F r α γ δ b).map (multivariateAlgFin2Equiv F r).toRingHom =
      bchCode2D F (r 0) (r 1) (α 0, α 1) γ δ b := by
  rw [bchCodeMD_def, bchCode2D_def, map_codeOfDefiningSetMD_fin2 hα₀ hα₁,
    bchDefiningSetMD_fin2_eq_bchDefiningSet2D]

end MultivariateBCHBridges

end Papers.arxiv_2402_04295
