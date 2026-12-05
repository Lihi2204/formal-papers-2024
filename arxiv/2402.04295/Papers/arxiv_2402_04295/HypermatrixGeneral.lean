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

public import Papers.arxiv_2402_04295.MultivariateAlgebras
public import Papers.arxiv_2402_04295.ApparentDistance

/-!
# Recursive Hypermatrix Strong Apparent Distance and Multivariate Proposition 3.6

This module formalizes the recursive $s$-dimensional hypermatrix strong apparent distance,
its code-level minimum-strong-apparent-distance characterization, Multivariate Proposition 3.6,
and exact $s = 1, 2$ bridges to `strongApparentDistVec` and
`strongApparentDistMatrix2D`:

* `hypercolumnMD`, `strongApparentDistHypermatrix`, `epsHypermatrixMD`, `maxConsecZeroHypercolMD`.
* `strongApparentDistCodeAtMD`, `minStrongApparentDistHypermatrix`,
  `strongApparentDistCodeAtMD_eq_minStrongApparentDist`.
* `minStrongApparentDistHypermatrix_eq_of_hypercolumn_eq_one` (Multivariate Proposition 3.6).
* Exact $s = 1, 2$ bridges: `strongApparentDistHypermatrix_fin1_eq_vec` and
  `strongApparentDistHypermatrix_fin2_eq_matrix2D`.

## Source correspondence

* `main.tex` (`arXiv:2402.04295v1`):
  * Section 3 (`\label{seccion distancia aparente}`, lines 140–202): recursive $s$-variate
    strong apparent distance $sd^*(M)$,
    $sd_{\hat\alpha}^*(C) = msd(M(\mathcal{D}_{\hat\alpha}(C)))$,
    and Proposition 3.6.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2402_04295

/-! ### Recursive $s$-variate hypermatrix strong apparent distance and Proposition 3.6 -/

section HypermatrixApparentDistanceMD

/-- The hypercolumn $H_M(k, c)$ fixing the $k$-th coordinate to $c \in \mathbb{Z}_{r_k}$. -/
def hypercolumnMD {R : Type*} {n : ℕ} {r : Fin (n + 1) → ℕ}
    (M : (∀ j, ZMod (r j)) → R) (k : Fin (n + 1)) (c : ZMod (r k)) :
    (∀ j : Fin n, ZMod (r (k.succAbove j))) → R := fun x ↦ M (k.insertNth c x)

theorem hypercolumnMD_def {R : Type*} {n : ℕ} {r : Fin (n + 1) → ℕ}
    (M : (∀ j, ZMod (r j)) → R) (k : Fin (n + 1)) (c : ZMod (r k)) :
    hypercolumnMD M k c = fun x ↦ M (k.insertNth c x) := (rfl)

@[simp, grind =] theorem hypercolumnMD_apply {R : Type*} {n : ℕ} {r : Fin (n + 1) → ℕ}
    (M : (∀ j, ZMod (r j)) → R) (k : Fin (n + 1)) (c : ZMod (r k))
    (x : ∀ j : Fin n, ZMod (r (k.succAbove j))) : hypercolumnMD M k c x = M (k.insertNth c x) :=
  (rfl)

/-- Recursive $s$-variate hypermatrix strong apparent distance $sd^*(M)$ (Definition 3.2). -/
noncomputable def strongApparentDistHypermatrix {R : Type*} [Zero R] :
    {s : ℕ} → {r : Fin s → ℕ} → [∀ j, NeZero (r j)] → ((∀ j : Fin s, ZMod (r j)) → R) → ℕ
  | 0, _, _, M => by classical exact if M = 0 then 0 else 1
  | _ + 1, r, _, M => Finset.univ.sup fun k ↦
      (Finset.univ.sup fun c : ZMod (r k) ↦ strongApparentDistHypermatrix (hypercolumnMD M k c)) *
      (Finset.univ.sup (fun b : ZMod (r k) ↦ consecZeroLen1D (hypercolumnMD M k) b) + 1)

section HypermatrixAux

variable {R : Type*} [Zero R] {n : ℕ} {r : Fin (n + 1) → ℕ} [∀ j, NeZero (r j)]

/-- Maximum strong apparent distance $\epsilon_M(k)$ among all $k$-hypercolumns of $M$. -/
noncomputable def epsHypermatrixMD (M : (∀ j, ZMod (r j)) → R) (k : Fin (n + 1)) : ℕ :=
  Finset.univ.sup fun c : ZMod (r k) ↦ strongApparentDistHypermatrix (hypercolumnMD M k c)

theorem epsHypermatrixMD_def (M : (∀ j, ZMod (r j)) → R) (k : Fin (n + 1)) : epsHypermatrixMD M k =
    Finset.univ.sup fun c : ZMod (r k) ↦ strongApparentDistHypermatrix (hypercolumnMD M k c) :=
  (rfl)

/-- Maximum number $\omega_M(k)$ of consecutive zero $k$-hypercolumns of $M$. -/
noncomputable def maxConsecZeroHypercolMD (M : (∀ j, ZMod (r j)) → R) (k : Fin (n + 1)) : ℕ :=
  Finset.univ.sup fun b : ZMod (r k) ↦ consecZeroLen1D (hypercolumnMD M k) b

theorem maxConsecZeroHypercolMD_def (M : (∀ j, ZMod (r j)) → R) (k : Fin (n + 1)) :
    maxConsecZeroHypercolMD M k =
      Finset.univ.sup fun b : ZMod (r k) ↦ consecZeroLen1D (hypercolumnMD M k) b := (rfl)

theorem strongApparentDistHypermatrix_succ (M : (∀ j, ZMod (r j)) → R) :
    strongApparentDistHypermatrix M =
      Finset.univ.sup fun k ↦ epsHypermatrixMD M k * (maxConsecZeroHypercolMD M k + 1) := (rfl)

end HypermatrixAux

theorem strongApparentDistHypermatrix_zero_dim {R : Type*} [Zero R] {r : Fin 0 → ℕ}
    [∀ j, NeZero (r j)] (M : (∀ j : Fin 0, ZMod (r j)) → R) :
    strongApparentDistHypermatrix M = by classical exact if M = 0 then 0 else 1 := (rfl)

@[simp] theorem strongApparentDistHypermatrix_zero {R : Type*} [Zero R] :
    ∀ {s : ℕ} {r : Fin s → ℕ} [∀ j, NeZero (r j)],
      strongApparentDistHypermatrix (0 : (∀ j : Fin s, ZMod (r j)) → R) = 0
  | 0, _, _ => by classical simp [strongApparentDistHypermatrix_zero_dim]
  | n + 1, r, _ => by
      rw [strongApparentDistHypermatrix_succ]
      refine Nat.eq_zero_of_le_zero <| Finset.sup_le fun k _ ↦ ?_
      have heps : epsHypermatrixMD (0 : (∀ j : Fin (n + 1), ZMod (r j)) → R) k = 0 :=
        Nat.eq_zero_of_le_zero <| Finset.sup_le fun c _ ↦ by
          have h0 : hypercolumnMD (0 : (∀ j : Fin (n + 1), ZMod (r j)) → R) k c = 0 := by ext; rfl
          rw [h0, strongApparentDistHypermatrix_zero]
      simp [heps]

private lemma insertNth_removeNth_eq {n : ℕ} {r : Fin (n + 1) → ℕ}
    (k : Fin (n + 1)) (x : ∀ j : Fin (n + 1), ZMod (r j)) :
    k.insertNth (x k) (fun j : Fin n ↦ x (k.succAbove j)) = x := by
  ext j; by_cases hjk : j = k
  · subst hjk; simp
  · rcases Fin.exists_succAbove_eq hjk with ⟨i, rfl⟩; simp

theorem one_le_strongApparentDistHypermatrix_of_ne_zero {R : Type*} [Zero R] :
    ∀ {s : ℕ} {r : Fin s → ℕ} [∀ j, NeZero (r j)]
      {M : (∀ j : Fin s, ZMod (r j)) → R}, M ≠ 0 → 1 ≤ strongApparentDistHypermatrix M
  | 0, _, _, M, hM => by classical simp [strongApparentDistHypermatrix_zero_dim, hM]
  | n + 1, r, _, M, hM => by
    have hex : ∃ x, M x ≠ 0 := by by_contra h; push Not at h; exact hM (_root_.funext h)
    rcases hex with ⟨x, hx⟩; let k : Fin (n + 1) := 0
    have hcol_ne : hypercolumnMD M k (x k) ≠ 0 := fun h0 ↦ hx <| by
      have h1 := congr_fun h0 (fun j ↦ x (k.succAbove j))
      rwa [hypercolumnMD_apply, insertNth_removeNth_eq] at h1
    have heps : 1 ≤ epsHypermatrixMD M k := le_trans
      (one_le_strongApparentDistHypermatrix_of_ne_zero hcol_ne)
      (Finset.le_sup (f := fun c ↦ strongApparentDistHypermatrix (hypercolumnMD M k c))
        (Finset.mem_univ (x k)))
    rw [strongApparentDistHypermatrix_succ]
    exact le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _) |> le_trans heps)
      (Finset.le_sup (f := fun j ↦ epsHypermatrixMD M j * (maxConsecZeroHypercolMD M j + 1))
        (Finset.mem_univ k))

theorem strongApparentDistHypermatrix_eq_one_of_forall_ne_zero {R : Type*} [Zero R] :
    ∀ {s : ℕ} {r : Fin s → ℕ} [∀ j, NeZero (r j)]
      {M : (∀ j : Fin s, ZMod (r j)) → R}, (∀ x, M x ≠ 0) → strongApparentDistHypermatrix M = 1
  | 0, r, _, M, hM => by
    have hne : M ≠ 0 := fun h0 ↦ hM (fun j ↦ Fin.elim0 j) (by rw [h0]; rfl)
    classical simp [strongApparentDistHypermatrix_zero_dim, hne]
  | n + 1, r, _, M, hM => le_antisymm
    (by
      rw [strongApparentDistHypermatrix_succ]
      refine Finset.sup_le fun k _ ↦ ?_
      have heps : epsHypermatrixMD M k ≤ 1 := Finset.sup_le fun c _ ↦
        (strongApparentDistHypermatrix_eq_one_of_forall_ne_zero (fun x ↦ hM (k.insertNth c x))).le
      have hmax : maxConsecZeroHypercolMD M k = 0 := Nat.eq_zero_of_le_zero <| Finset.sup_le
        fun b _ ↦ (consecZeroLen1D_eq_zero_of_ne_zero fun h0 ↦
          hM (k.insertNth b 0) (by simpa [hypercolumnMD_apply] using congr_fun h0 0)).le
      rw [hmax]; simpa using heps)
    (one_le_strongApparentDistHypermatrix_of_ne_zero fun h0 ↦ hM 0 (by rw [h0]; rfl))

theorem strongApparentDistHypermatrix_congr {R S : Type*} [Zero R] [Zero S] :
    ∀ {s : ℕ} {r : Fin s → ℕ} [∀ j, NeZero (r j)]
      {M₁ : (∀ j : Fin s, ZMod (r j)) → R} {M₂ : (∀ j : Fin s, ZMod (r j)) → S},
      (∀ x, M₁ x = 0 ↔ M₂ x = 0) →
      strongApparentDistHypermatrix M₁ = strongApparentDistHypermatrix M₂
  | 0, _, _, M₁, M₂, h => by
    classical
    have h0 : M₁ = 0 ↔ M₂ = 0 := by simp only [funext_iff, Pi.zero_apply, h]
    simp [strongApparentDistHypermatrix_zero_dim, h0]
  | n + 1, r, _, M₁, M₂, h => by
    rw [strongApparentDistHypermatrix_succ, strongApparentDistHypermatrix_succ]
    refine Finset.sup_congr rfl fun k _ ↦ ?_
    have heps : epsHypermatrixMD M₁ k = epsHypermatrixMD M₂ k :=
      Finset.sup_congr rfl fun c _ ↦ strongApparentDistHypermatrix_congr fun x ↦ h (k.insertNth c x)
    have hmax : maxConsecZeroHypercolMD M₁ k = maxConsecZeroHypercolMD M₂ k :=
      Finset.sup_congr rfl fun b _ ↦ consecZeroLen1D_congr
        (fun c ↦ by simp only [funext_iff, Pi.zero_apply, hypercolumnMD_apply, h]) b
    rw [heps, hmax]

/-- Strong apparent distance $sd_{\hat\alpha}^*(C)$ of an $s$-variate abelian code $C$. -/
noncomputable def strongApparentDistCodeAtMD {F L : Type*} [Field F] [Field L] [Algebra F L]
    {s : ℕ} {r : Fin s → ℕ} [∀ j, NeZero (r j)] (α : Fin s → L)
    (C : MultivariateAbelianCode F r) : ℕ :=
  sInf ((fun e : MultivariateAbelianGroupAlg F r ↦
    strongApparentDistHypermatrix (coeffTensorMD (dftMD α e))) ''
    {e : MultivariateAbelianGroupAlg F r | e ∈ C ∧ e ≠ 0 ∧ IsIdempotentElem e})

theorem strongApparentDistCodeAtMD_def {F L : Type*} [Field F] [Field L] [Algebra F L]
    {s : ℕ} {r : Fin s → ℕ} [∀ j, NeZero (r j)] (α : Fin s → L)
    (C : MultivariateAbelianCode F r) : strongApparentDistCodeAtMD α C =
      sInf ((fun e : MultivariateAbelianGroupAlg F r ↦
        strongApparentDistHypermatrix (coeffTensorMD (dftMD α e))) ''
        {e : MultivariateAbelianGroupAlg F r | e ∈ C ∧ e ≠ 0 ∧ IsIdempotentElem e}) := (rfl)

/-- Minimum strong apparent distance $msd(M(D))$ of an $s$-dimensional $q$-orbit hypermatrix. -/
noncomputable def minStrongApparentDistHypermatrix {s : ℕ} {r : Fin s → ℕ} [∀ j, NeZero (r j)]
    (q : ℕ) (D : Finset (∀ j, ZMod (r j))) : ℕ :=
  sInf ((fun D' : Finset (∀ j, ZMod (r j)) ↦
    strongApparentDistHypermatrix (affordedHypermatrixMD ℕ D')) ''
    {D' : Finset (∀ j, ZMod (r j)) | IsQOrbitClosedMD q D' ∧ D ⊆ D' ∧ D' ≠ Finset.univ})

theorem minStrongApparentDistHypermatrix_def {s : ℕ} {r : Fin s → ℕ} [∀ j, NeZero (r j)]
    (q : ℕ) (D : Finset (∀ j, ZMod (r j))) : minStrongApparentDistHypermatrix q D =
      sInf ((fun D' : Finset (∀ j, ZMod (r j)) ↦
        strongApparentDistHypermatrix (affordedHypermatrixMD ℕ D')) ''
        {D' : Finset (∀ j, ZMod (r j)) | IsQOrbitClosedMD q D' ∧ D ⊆ D' ∧ D' ≠ Finset.univ}) :=
  (rfl)

/-- For any $s$-variate semisimple abelian code $C$,
$sd_{\hat\alpha}^*(C) = msd(M(\mathcal{D}_{\hat\alpha}(C)))$. -/
theorem strongApparentDistCodeAtMD_eq_minStrongApparentDist {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {s : ℕ} {r : Fin s → ℕ} [∀ j, NeZero (r j)] {α : Fin s → L}
    (hα : IsMultivariatePrimitiveRoot r α) (hcop : ∀ j, Nat.Coprime (r j) (Fintype.card F))
    (C : MultivariateAbelianCode F r) : strongApparentDistCodeAtMD α C =
      minStrongApparentDistHypermatrix (Fintype.card F) (definingSetMD α C) := by
  have hα' := (isMultivariatePrimitiveRoot_def r α).mp hα
  rw [strongApparentDistCodeAtMD_def, minStrongApparentDistHypermatrix_def]
  congr 1; ext m; constructor
  · rintro ⟨e, ⟨heC, he0, _⟩, rfl⟩
    refine ⟨polyDefiningSetMD α e,
      ⟨isQOrbitClosedMD_polyDefiningSetMD (fun j ↦ (hα' j).pow_eq_one) e,
        fun a ha ↦ mem_polyDefiningSetMD_iff.mpr ((mem_definingSetMD_iff.mp ha) e heC),
        fun huniv ↦ he0 <| evalAtRootMD_injective (L := L) hα hcop <| _root_.funext fun a ↦ by
          dsimp only; rw [evalAtRootMD_zero]
          exact mem_polyDefiningSetMD_iff.mp (huniv ▸ Finset.mem_univ a)⟩,
      strongApparentDistHypermatrix_congr fun a ↦ ?_⟩
    rw [coeffTensorMD_dftMD, affordedHypermatrixMD_apply]
    by_cases h0 : evalAtRootMD e α a = 0 <;> simp [h0]
  · rintro ⟨D', ⟨hD', hsub, hne_univ⟩, rfl⟩
    have heC : idempotentOfOrbitSetMD F α D' ∈ C := by
      rw [← codeOfDefiningSetMD_definingSetMD hα hcop C,
        mem_codeOfDefiningSetMD_iff (fun j ↦ (hα' j).pow_eq_one)]
      intro a ha; rw [evalAtRootMD_idempotentOfOrbitSetMD hα hcop hD', affordedHypermatrixMD_apply]
      simp [hsub ha]
    have he0 : idempotentOfOrbitSetMD F α D' ≠ 0 := fun h0 ↦ hne_univ <| Finset.ext fun a ↦ by
      simp only [Finset.mem_univ, iff_true]
      have h1 := evalAtRootMD_idempotentOfOrbitSetMD hα hcop hD' a
      rw [h0, evalAtRootMD_zero, affordedHypermatrixMD_apply] at h1
      by_contra hnot; simp [hnot] at h1
    refine ⟨idempotentOfOrbitSetMD F α D',
      ⟨heC, he0, isIdempotentElem_idempotentOfOrbitSetMD (F := F) hα hcop hD'⟩, ?_⟩
    dsimp only; rw [dftMD_idempotentOfOrbitSetMD hα hcop hD']
    exact strongApparentDistHypermatrix_congr fun a ↦ by
      simp only [affordedHypermatrixMD_apply]; split_ifs <;> simp

/-- **Multivariate Proposition 3.6**:
if $D \ne \mathrm{univ}$ is $q$-orbit closed and $sd^*(M(D)) = (\omega_{M(D)}(k) + 1) \cdot
sd^*(H_{M(D)}(k, b))$ with $sd^*(H_{M(D)}(k, b)) = 1$, then $msd(M(D)) = sd^*(M(D))$. -/
theorem minStrongApparentDistHypermatrix_eq_of_hypercolumn_eq_one {n : ℕ} {r : Fin (n + 1) → ℕ}
    [∀ j, NeZero (r j)] {q : ℕ} {D : Finset (∀ j, ZMod (r j))}
    (hD : IsQOrbitClosedMD q D) (hne : D ≠ Finset.univ) {k : Fin (n + 1)} {b : ZMod (r k)}
    (hinv : strongApparentDistHypermatrix (affordedHypermatrixMD ℕ D) =
      (maxConsecZeroHypercolMD (affordedHypermatrixMD ℕ D) k + 1) *
        strongApparentDistHypermatrix (hypercolumnMD (affordedHypermatrixMD ℕ D) k b))
    (hcol1 : strongApparentDistHypermatrix (hypercolumnMD (affordedHypermatrixMD ℕ D) k b) = 1) :
    minStrongApparentDistHypermatrix q D =
      strongApparentDistHypermatrix (affordedHypermatrixMD ℕ D) := by
  rw [minStrongApparentDistHypermatrix_def]
  have hmem : strongApparentDistHypermatrix (affordedHypermatrixMD ℕ D) ∈
      (fun D' : Finset (∀ j, ZMod (r j)) ↦
        strongApparentDistHypermatrix (affordedHypermatrixMD ℕ D')) ''
      {D' : Finset (∀ j, ZMod (r j)) | IsQOrbitClosedMD q D' ∧ D ⊆ D' ∧ D' ≠ Finset.univ} :=
    ⟨D, ⟨hD, Finset.Subset.refl D, hne⟩, rfl⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_; rw [le_csInf_iff' ⟨_, hmem⟩]
  rintro _ ⟨D', ⟨_, hsub, hne'⟩, rfl⟩; dsimp only; rw [hinv, hcol1, mul_one]
  have hex : ∃ x, affordedHypermatrixMD ℕ D' x ≠ 0 := by
    by_contra h; push Not at h; apply hne'; ext a; simp only [Finset.mem_univ, iff_true]
    have ha := h a; rw [affordedHypermatrixMD_apply] at ha; by_contra hnot; simp [hnot] at ha
  rcases hex with ⟨x, hx⟩
  have hcol_ne : hypercolumnMD (affordedHypermatrixMD ℕ D') k (x k) ≠ 0 := fun h0 ↦ hx <| by
    have h1 := congr_fun h0 (fun j ↦ x (k.succAbove j))
    rwa [hypercolumnMD_apply, insertNth_removeNth_eq] at h1
  have heps : 1 ≤ epsHypermatrixMD (affordedHypermatrixMD ℕ D') k :=
    le_trans (one_le_strongApparentDistHypermatrix_of_ne_zero hcol_ne)
      (Finset.le_sup (f := fun c ↦
        strongApparentDistHypermatrix (hypercolumnMD (affordedHypermatrixMD ℕ D') k c))
        (Finset.mem_univ (x k)))
  have hmax : maxConsecZeroHypercolMD (affordedHypermatrixMD ℕ D) k ≤
      maxConsecZeroHypercolMD (affordedHypermatrixMD ℕ D') k := Finset.sup_mono_fun fun c _ ↦
    consecZeroLen1D_le_of_imp_eq_zero (fun h0 ↦ hcol_ne (by simpa using congr_fun h0 (x k)))
      (fun c' hc' ↦ _root_.funext fun y ↦ by
        have hy := congr_fun hc' y
        simp only [hypercolumnMD_apply, affordedHypermatrixMD_apply, Pi.zero_apply] at hy ⊢
        by_cases hmemD : k.insertNth c' y ∈ D
        · simp [hsub hmemD]
        · simp [hmemD] at hy) c
  rw [strongApparentDistHypermatrix_succ]
  exact le_trans (le_trans (Nat.add_le_add_right hmax 1) (Nat.le_mul_of_pos_left _ heps))
    (Finset.le_sup (f := fun j ↦ epsHypermatrixMD (affordedHypermatrixMD ℕ D') j *
      (maxConsecZeroHypercolMD (affordedHypermatrixMD ℕ D') j + 1)) (Finset.mem_univ k))

end HypermatrixApparentDistanceMD

/-! ### Exact $s = 1$ and $s = 2$ hypermatrix strong apparent distance bridges -/

section HypermatrixDistanceBridges

private lemma dep_cast_eq {ι : Type*} {P : ι → Sort*} {i j : ι} (h : i = j) (f : ∀ k, P k) :
    cast (congrArg P h) (f i) = f j := by subst h; rfl

private lemma strongApparentDistVec_cast {R : Type*} [Zero R] {n m : ℕ}
    [NeZero n] [NeZero m] (h : n = m) (u : ZMod n → R) (v : ZMod m → R)
    (huv : ∀ x, u x = v (cast (congrArg ZMod h) x)) :
    strongApparentDistVec u = strongApparentDistVec v := by
  subst h; congr 1; ext x; exact huv x

/-- For $s = 1$, recursive hypermatrix strong apparent distance coincides with 1D vector strong
apparent distance `strongApparentDistVec`. -/
theorem strongApparentDistHypermatrix_fin1_eq_vec {R : Type*} [Zero R] {r : Fin 1 → ℕ}
    [∀ j, NeZero (r j)] (M : (∀ j : Fin 1, ZMod (r j)) → R) (v : ZMod (r 0) → R)
    (hMv : ∀ x, M x = v (x 0)) :
    strongApparentDistHypermatrix M = strongApparentDistVec v := by
  have hcol0 (c : ZMod (r 0)) : hypercolumnMD M 0 c = 0 ↔ v c = 0 := by
    constructor
    · intro h0
      have h1 := congr_fun h0 (fun j : Fin 0 ↦ Fin.elim0 j)
      rwa [hypercolumnMD_apply, hMv, Fin.insertNth_apply_same] at h1
    · intro h0
      ext y
      simp only [hypercolumnMD_apply, Pi.zero_apply, hMv, Fin.insertNth_apply_same, h0]
  have hsd_zero (c : ZMod (r 0)) (hc : v c = 0) :
      strongApparentDistHypermatrix (hypercolumnMD M 0 c) = 0 := by
    rw [(hcol0 c).mpr hc, strongApparentDistHypermatrix_zero]
  have hsd_ne (c : ZMod (r 0)) (hc : v c ≠ 0) :
      strongApparentDistHypermatrix (hypercolumnMD M 0 c) = 1 :=
    strongApparentDistHypermatrix_eq_one_of_forall_ne_zero fun y ↦ by
      rw [show y = fun j ↦ Fin.elim0 j from _root_.funext fun j ↦ Fin.elim0 j,
        hypercolumnMD_apply, hMv, Fin.insertNth_apply_same]
      exact hc
  have hconsec (b : ZMod (r 0)) :
      consecZeroLen1D (hypercolumnMD M 0) b = consecZeroLen1D v b :=
    consecZeroLen1D_congr hcol0 b
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  rw [strongApparentDistHypermatrix_succ, huniv, Finset.sup_singleton]
  by_cases hv : v = 0
  · subst hv
    have heps : epsHypermatrixMD M 0 = 0 := by
      rw [epsHypermatrixMD_def]
      exact Nat.eq_zero_of_le_zero <| Finset.sup_le fun c _ ↦ by rw [hsd_zero c rfl]
    simp [heps]
  · have hex : ∃ c : ZMod (r 0), v c ≠ 0 := by
      by_contra h; push Not at h; exact hv (_root_.funext h)
    rcases hex with ⟨c₀, hc₀⟩
    have heps : epsHypermatrixMD M 0 = 1 := le_antisymm
      (by
        rw [epsHypermatrixMD_def]
        refine Finset.sup_le fun c _ ↦ ?_
        by_cases hc : v c = 0
        · rw [hsd_zero c hc]; exact Nat.zero_le 1
        · rw [hsd_ne c hc])
      (by
        rw [epsHypermatrixMD_def]
        have h1 : strongApparentDistHypermatrix (hypercolumnMD M 0 c₀) = 1 := hsd_ne c₀ hc₀
        exact le_trans h1.ge
          (Finset.le_sup (f := fun c ↦ strongApparentDistHypermatrix (hypercolumnMD M 0 c))
            (Finset.mem_univ c₀)))
    have hmax : maxConsecZeroHypercolMD M 0 + 1 = strongApparentDistVec v := by
      rw [maxConsecZeroHypercolMD_def, strongApparentDistVec_of_ne_zero hv]
      simp_rw [hconsec]
      refine le_antisymm ?_ (Finset.sup_le fun b _ ↦ Nat.add_le_add_right
        (Finset.le_sup (f := fun x ↦ consecZeroLen1D v x) (Finset.mem_univ b)) 1)
      obtain ⟨b₀, _, hb₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun b ↦ consecZeroLen1D v b)
      rw [hb₀]
      exact Finset.le_sup (f := fun b ↦ consecZeroLen1D v b + 1) (Finset.mem_univ b₀)
    rw [heps, one_mul, hmax]

/-- For $s = 2$, recursive hypermatrix strong apparent distance coincides with 2D matrix strong
apparent distance `strongApparentDistMatrix2D`. -/
theorem strongApparentDistHypermatrix_fin2_eq_matrix2D {R : Type*} [Zero R] {r : Fin 2 → ℕ}
    [∀ j, NeZero (r j)] (M : (∀ j : Fin 2, ZMod (r j)) → R)
    (M₂ : ZMod (r 0) × ZMod (r 1) → R) (hM : ∀ x, M x = M₂ (x 0, x 1)) :
    strongApparentDistHypermatrix M = strongApparentDistMatrix2D M₂ := by
  have hsucc0 : (0 : Fin 2).succAbove 0 = 1 := by decide
  have hsucc1 : (1 : Fin 2).succAbove 0 = 0 := by decide
  let e0 : ZMod (r ((0 : Fin 2).succAbove 0)) ≃ ZMod (r 1) :=
    Equiv.cast (congrArg (fun k ↦ ZMod (r k)) hsucc0)
  let e1 : ZMod (r ((1 : Fin 2).succAbove 0)) ≃ ZMod (r 0) :=
    Equiv.cast (congrArg (fun k ↦ ZMod (r k)) hsucc1)
  let u0 : ZMod (r 0) → ZMod (r ((0 : Fin 2).succAbove 0)) → R :=
    fun c z ↦ matrixRow M₂ c (e0 z)
  let u1 : ZMod (r 1) → ZMod (r ((1 : Fin 2).succAbove 0)) → R :=
    fun c z ↦ matrixCol M₂ c (e1 z)
  have hrow_eq (c : ZMod (r 0)) (y : ∀ j : Fin 1, ZMod (r ((0 : Fin 2).succAbove j))) :
      hypercolumnMD M 0 c y = u0 c (y 0) := by
    rw [hypercolumnMD_apply, hM, Fin.insertNth_apply_same]
    have hy : e0 (y 0) = (Fin.insertNth (α := fun k ↦ ZMod (r k)) 0 c y) 1 := by
      have h1 : Fin.insertNth (α := fun k ↦ ZMod (r k)) 0 c y ((0 : Fin 2).succAbove 0) = y 0 :=
        @Fin.insertNth_apply_succAbove _ (fun k ↦ ZMod (r k)) 0 c y 0
      rw [← h1]
      exact dep_cast_eq hsucc0 (Fin.insertNth (α := fun k ↦ ZMod (r k)) 0 c y)
    dsimp only [u0]; rw [matrixRow_apply, hy]
  have hcol_eq (c : ZMod (r 1)) (y : ∀ j : Fin 1, ZMod (r ((1 : Fin 2).succAbove j))) :
      hypercolumnMD M 1 c y = u1 c (y 0) := by
    rw [hypercolumnMD_apply, hM, Fin.insertNth_apply_same]
    have hy : e1 (y 0) = (Fin.insertNth (α := fun k ↦ ZMod (r k)) 1 c y) 0 := by
      have h1 : Fin.insertNth (α := fun k ↦ ZMod (r k)) 1 c y ((1 : Fin 2).succAbove 0) = y 0 :=
        @Fin.insertNth_apply_succAbove _ (fun k ↦ ZMod (r k)) 1 c y 0
      rw [← h1]
      exact dep_cast_eq hsucc1 (Fin.insertNth (α := fun k ↦ ZMod (r k)) 1 c y)
    dsimp only [u1]; rw [matrixCol_apply, hy]
  have hrow_iff (c : ZMod (r 0)) : hypercolumnMD M 0 c = 0 ↔ matrixRow M₂ c = 0 := by
    constructor
    · intro h0; ext j
      let y : ∀ k : Fin 1, ZMod (r ((0 : Fin 2).succAbove k)) := fun k ↦
        cast (congrArg (fun i ↦ ZMod (r ((0 : Fin 2).succAbove i))) (Fin.eq_zero k).symm)
          (e0.symm j)
      have hj := congr_fun h0 y
      have hy0 : y 0 = e0.symm j := cast_eq _ _
      rw [hrow_eq, hy0] at hj
      dsimp only [u0] at hj
      rw [matrixRow_apply, e0.apply_symm_apply, Pi.zero_apply] at hj
      rwa [matrixRow_apply, Pi.zero_apply]
    · intro h0; ext y
      rw [Pi.zero_apply, hrow_eq]
      exact congr_fun h0 (e0 (y 0))
  have hcol_iff (c : ZMod (r 1)) : hypercolumnMD M 1 c = 0 ↔ matrixCol M₂ c = 0 := by
    constructor
    · intro h0; ext i
      let y : ∀ k : Fin 1, ZMod (r ((1 : Fin 2).succAbove k)) := fun k ↦
        cast (congrArg (fun k' ↦ ZMod (r ((1 : Fin 2).succAbove k'))) (Fin.eq_zero k).symm)
          (e1.symm i)
      have hi := congr_fun h0 y
      have hy0 : y 0 = e1.symm i := cast_eq _ _
      rw [hcol_eq, hy0] at hi
      dsimp only [u1] at hi
      rw [matrixCol_apply, e1.apply_symm_apply, Pi.zero_apply] at hi
      rwa [matrixCol_apply, Pi.zero_apply]
    · intro h0; ext y
      rw [Pi.zero_apply, hcol_eq]
      exact congr_fun h0 (e1 (y 0))
  have heps0 : epsHypermatrixMD M 0 = epsMatrixRow2D M₂ := by
    rw [epsHypermatrixMD_def, epsMatrixRow2D_def]
    refine Finset.sup_congr rfl fun c _ ↦ ?_
    rw [strongApparentDistHypermatrix_fin1_eq_vec (hypercolumnMD M 0 c) (u0 c) (hrow_eq c)]
    exact strongApparentDistVec_cast (congrArg r hsucc0) (u0 c) (matrixRow M₂ c) (fun _ ↦ rfl)
  have heps1 : epsHypermatrixMD M 1 = epsMatrixCol2D M₂ := by
    rw [epsHypermatrixMD_def, epsMatrixCol2D_def]
    refine Finset.sup_congr rfl fun c _ ↦ ?_
    rw [strongApparentDistHypermatrix_fin1_eq_vec (hypercolumnMD M 1 c) (u1 c) (hcol_eq c)]
    exact strongApparentDistVec_cast (congrArg r hsucc1) (u1 c) (matrixCol M₂ c) (fun _ ↦ rfl)
  have hmax0 : maxConsecZeroHypercolMD M 0 = maxConsecZeroRow2D M₂ := by
    rw [maxConsecZeroHypercolMD_def, maxConsecZeroRow2D_def]
    refine Finset.sup_congr rfl fun b _ ↦ ?_
    rw [consecZeroRowLen2D_def]
    exact consecZeroLen1D_congr hrow_iff b
  have hmax1 : maxConsecZeroHypercolMD M 1 = maxConsecZeroCol2D M₂ := by
    rw [maxConsecZeroHypercolMD_def, maxConsecZeroCol2D_def]
    refine Finset.sup_congr rfl fun b _ ↦ ?_
    rw [consecZeroColLen2D_def]
    exact consecZeroLen1D_congr hcol_iff b
  rw [strongApparentDistHypermatrix_succ, strongApparentDistMatrix2D_def,
    strongApparentDistMatrixVar1_def, strongApparentDistMatrixVar2_def]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sup_insert, Finset.sup_singleton, heps0, heps1, hmax0, hmax1]

end HypermatrixDistanceBridges

end Papers.arxiv_2402_04295
