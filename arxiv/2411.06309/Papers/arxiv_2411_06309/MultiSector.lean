module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided MIMO Systems",
   arXiv:2411.06309 (v2), https://arxiv.org/abs/2411.06309v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06309.ChannelModel

/-!
# Multi-Sector, Hybrid, and Reflective Multi-RIS Channel Models

This module formalizes Section V of Nerini–Gradoni–Clerckx (`arXiv:2411.06309v2`) under standard
Lean axioms: multi-sector RIS port partitioning into `S ℓ` sectors of `N_S ℓ = N_I / S ℓ` elements
each, rectangular two-RIS sector block assembly, the Kronecker-delta scattering shift identity,
heterogeneous-dimension multi-hop channel cascades, exact reduction of the multi-hop channel model
under sector isolation, and reflective, hybrid, and transmissive operating-mode consequences
including the transmissive-mode coincidence theorem.

## Main declarations

* `Papers.arxiv_2411_06309.ofSectorBlocks`, `Papers.arxiv_2411_06309.sectorBlockEntry`,
  `Papers.arxiv_2411_06309.colBlockEntry`, `Papers.arxiv_2411_06309.rowBlockEntry`:
  rectangular sector-block matrix assembly and extraction.
* `Papers.arxiv_2411_06309.kroneckerDelta`,
  `Papers.arxiv_2411_06309.blockEntry_sub_one_eq_sub_kroneckerDelta`: Kronecker delta on sector
  indices and sector-block decomposition of `Θ - I`.
* `Papers.arxiv_2411_06309.sectorPortEquiv`, `Papers.arxiv_2411_06309.txSectorBlock`,
  `Papers.arxiv_2411_06309.rxSectorBlock`, `Papers.arxiv_2411_06309.hopSectorBlock`,
  `Papers.arxiv_2411_06309.risSectorBlock`: port partitioning of `Fin N_I` into `S ℓ` sectors of
  `N_S ℓ` elements.
* `Papers.arxiv_2411_06309.hetMultiHopChannel`,
  `Papers.arxiv_2411_06309.channelMultiSectorPhysics`,
  `Papers.arxiv_2411_06309.channelMultiSectorWidelyUsed`: heterogeneous-dimension multi-sector
  cascaded channel models with and without structural scattering.
* `Papers.arxiv_2411_06309.channelPhysics_eq_channelMultiSectorPhysics`: derivation of the
  multi-sector cascaded channel from `channelPhysics` under sector isolation.
* `Papers.arxiv_2411_06309.channelMultiSectorPhysics_eq_channelPhysics_of_all_reflective`,
  `Papers.arxiv_2411_06309.channelMultiSectorPhysics_eq_widelyUsed_of_transmissive`:
  all-reflective recovery of `channelPhysics` and transmissive-mode coincidence.

## Source correspondence

* `main.tex`: `\label{sec:model-multi-sector}`, `\label{eq:Hprime-MS}`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

namespace Papers.arxiv_2411_06309

open scoped Matrix BigOperators

/-! ### Sector Block Matrix Assembly and Kronecker Delta -/

section SectorBlocks

variable {m₁ o₁ m₂ o₂ m n o R : Type*}

/-- Extract the `s`-th vertical block of a block-column matrix on `(m × o) × n`. -/
def colBlockEntry (M : Matrix (m × o) n R) (s : o) : Matrix m n R :=
  M.submatrix (fun r ↦ (r, s)) id

lemma colBlockEntry_def (M : Matrix (m × o) n R) (s : o) :
    colBlockEntry M s = M.submatrix (fun r ↦ (r, s)) id := by rfl

@[simp]
lemma colBlockEntry_apply (M : Matrix (m × o) n R) (s : o) (r : m) (c : n) :
    colBlockEntry M s r c = M (r, s) c := by rfl

@[simp]
lemma colBlockEntry_colBlock (B : o → Matrix m n R) (s : o) :
    colBlockEntry (colBlock B) s = B s := by ext r c; simp

@[simp]
lemma colBlock_colBlockEntry (M : Matrix (m × o) n R) :
    colBlock (colBlockEntry M) = M := by ext ⟨r, s⟩ c; simp

/-- Transpose representation `[B_1ᵀ, ..., B_Sᵀ]ᵀ = colBlock B` for transmitter-to-RIS sector
partitioning. -/
theorem transpose_rowBlock_transpose (B : o → Matrix m n R) :
    (rowBlock fun s ↦ (B s)ᵀ)ᵀ = colBlock B := by ext ⟨r, s⟩ c; simp

/-- Extract the `s`-th horizontal block of a block-row matrix on `m × (n × o)`. -/
def rowBlockEntry (M : Matrix m (n × o) R) (s : o) : Matrix m n R :=
  M.submatrix id (fun c ↦ (c, s))

lemma rowBlockEntry_def (M : Matrix m (n × o) R) (s : o) :
    rowBlockEntry M s = M.submatrix id (fun c ↦ (c, s)) := by rfl

@[simp]
lemma rowBlockEntry_apply (M : Matrix m (n × o) R) (s : o) (r : m) (c : n) :
    rowBlockEntry M s r c = M r (c, s) := by rfl

@[simp]
lemma rowBlockEntry_rowBlock (B : o → Matrix m n R) (s : o) :
    rowBlockEntry (rowBlock B) s = B s := by ext r c; simp

@[simp]
lemma rowBlock_rowBlockEntry (M : Matrix m (n × o) R) :
    rowBlock (rowBlockEntry M) = M := by ext r ⟨c, s⟩; simp

/-- Extract the `(t, s)`-th rectangular sector block of a matrix on `(m₂ × o₂) × (m₁ × o₁)`. -/
def sectorBlockEntry (M : Matrix (m₂ × o₂) (m₁ × o₁) R) (t : o₂) (s : o₁) : Matrix m₂ m₁ R :=
  M.submatrix (fun r ↦ (r, t)) (fun c ↦ (c, s))

lemma sectorBlockEntry_def (M : Matrix (m₂ × o₂) (m₁ × o₁) R) (t : o₂) (s : o₁) :
    sectorBlockEntry M t s = M.submatrix (fun r ↦ (r, t)) (fun c ↦ (c, s)) := by rfl

@[simp]
lemma sectorBlockEntry_apply (M : Matrix (m₂ × o₂) (m₁ × o₁) R) (t : o₂) (s : o₁)
    (r : m₂) (c : m₁) :
    sectorBlockEntry M t s r c = M (r, t) (c, s) := by rfl

/-- Assemble rectangular sector blocks `B t s : Matrix m₂ m₁ R` into a matrix on
`(m₂ × o₂) × (m₁ × o₁)`, supporting inter-RIS hops with distinct sector counts and per-sector
element counts. -/
def ofSectorBlocks (B : o₂ → o₁ → Matrix m₂ m₁ R) : Matrix (m₂ × o₂) (m₁ × o₁) R :=
  Matrix.of fun (r, t) (c, s) ↦ B t s r c

lemma ofSectorBlocks_def (B : o₂ → o₁ → Matrix m₂ m₁ R) :
    ofSectorBlocks B = Matrix.of fun (r, t) (c, s) ↦ B t s r c := by rfl

@[simp]
lemma ofSectorBlocks_apply (B : o₂ → o₁ → Matrix m₂ m₁ R) (r : m₂) (t : o₂) (c : m₁) (s : o₁) :
    ofSectorBlocks B (r, t) (c, s) = B t s r c := by rfl

@[simp]
lemma sectorBlockEntry_ofSectorBlocks (B : o₂ → o₁ → Matrix m₂ m₁ R) (t : o₂) (s : o₁) :
    sectorBlockEntry (ofSectorBlocks B) t s = B t s := by ext r c; simp

@[simp]
lemma ofSectorBlocks_sectorBlockEntry (M : Matrix (m₂ × o₂) (m₁ × o₁) R) :
    ofSectorBlocks (sectorBlockEntry M) = M := by ext ⟨r, t⟩ ⟨c, s⟩; simp

lemma ofSectorBlocks_eq_ofBlockMatrix (B : o → o → Matrix m n R) :
    ofSectorBlocks B = ofBlockMatrix B := by ext ⟨r, t⟩ ⟨c, s⟩; simp

lemma sectorBlockEntry_eq_blockEntry (M : Matrix (m × o) (n × o) R) (t s : o) :
    sectorBlockEntry M t s = blockEntry M t s := by ext r c; simp

/-- Complex-valued Kronecker delta equal to `1` when `t = s` and `0` when `t ≠ s`. -/
def kroneckerDelta {α : Type*} [DecidableEq α] (t s : α) : ℂ :=
  if t = s then 1 else 0

lemma kroneckerDelta_def {α : Type*} [DecidableEq α] (t s : α) :
    kroneckerDelta t s = if t = s then 1 else 0 := by rfl

@[simp]
lemma kroneckerDelta_self {α : Type*} [DecidableEq α] (s : α) :
    kroneckerDelta s s = 1 := by simp [kroneckerDelta]

@[simp]
lemma kroneckerDelta_of_ne {α : Type*} [DecidableEq α] {t s : α} (h : t ≠ s) :
    kroneckerDelta t s = 0 := by simp [kroneckerDelta, h]

lemma kroneckerDelta_comm {α : Type*} [DecidableEq α] (t s : α) :
    kroneckerDelta t s = kroneckerDelta s t := by
  by_cases h : t = s
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Sector-block decomposition of `Θ - I`: the `(t, s)` block of `Θ - 1` equals
`Θ^{(t,s)} - δ_{t,s} I`. -/
theorem blockEntry_sub_one_eq_sub_kroneckerDelta {N_sec S_sec : ℕ}
    (Θ : Matrix (Fin N_sec × Fin S_sec) (Fin N_sec × Fin S_sec) ℂ) (t s : Fin S_sec) :
    blockEntry (Θ - 1) t s = blockEntry Θ t s - kroneckerDelta t s • 1 := by
  rw [blockEntry_sub, blockEntry_one, kroneckerDelta_def]
  by_cases h : t = s <;> simp [h]

/-- Diagonal sector blocks (`t = s`) of `Θ - I` equal `Θ^{(s,s)} - I`. -/
theorem blockEntry_sub_one_self {N_sec S_sec : ℕ}
    (Θ : Matrix (Fin N_sec × Fin S_sec) (Fin N_sec × Fin S_sec) ℂ) (s : Fin S_sec) :
    blockEntry (Θ - 1) s s = blockEntry Θ s s - 1 := by
  rw [blockEntry_sub_one_eq_sub_kroneckerDelta, kroneckerDelta_self, one_smul]

/-- Off-diagonal sector blocks (`t ≠ s`) of `Θ - I` equal `Θ^{(t,s)}` with no identity shift. -/
theorem blockEntry_sub_one_of_ne {N_sec S_sec : ℕ}
    (Θ : Matrix (Fin N_sec × Fin S_sec) (Fin N_sec × Fin S_sec) ℂ)
    {t s : Fin S_sec} (h : t ≠ s) :
    blockEntry (Θ - 1) t s = blockEntry Θ t s := by
  rw [blockEntry_sub_one_eq_sub_kroneckerDelta, kroneckerDelta_of_ne h, zero_smul, sub_zero]

/-- Full block-matrix reconstruction `Θ - 1 = [Θ^{(t,s)} - δ_{t,s} I]_{t,s}`. -/
theorem sub_one_eq_ofBlockMatrix_sub_kroneckerDelta {N_sec S_sec : ℕ}
    (Θ : Matrix (Fin N_sec × Fin S_sec) (Fin N_sec × Fin S_sec) ℂ) :
    Θ - 1 = ofBlockMatrix fun t s ↦ blockEntry Θ t s - kroneckerDelta t s • 1 := by
  ext ⟨r, t⟩ ⟨c, s⟩
  rw [← blockEntry_apply (Θ - 1) t s r c, blockEntry_sub_one_eq_sub_kroneckerDelta,
    ofBlockMatrix_apply]

end SectorBlocks

/-! ### Multi-Sector RIS Port Indexing on `Fin N_I` -/

section PortPartition

/-- Contiguous sector-port equivalence `Fin N_sec × Fin S_sec ≃ Fin N_I` induced by
`N_sec * S_sec = N_I`, mapping element `r` of sector `s` to port `r + N_sec * s`. -/
def sectorPortEquiv {N_sec S_sec N_I : ℕ} (h : N_sec * S_sec = N_I) :
    Fin N_sec × Fin S_sec ≃ Fin N_I :=
  (Equiv.prodComm (Fin N_sec) (Fin S_sec)).trans
    (finProdFinEquiv.trans (finCongr (by rw [Nat.mul_comm, h])))

lemma sectorPortEquiv_def {N_sec S_sec N_I : ℕ} (h : N_sec * S_sec = N_I) :
    sectorPortEquiv h =
      (Equiv.prodComm (Fin N_sec) (Fin S_sec)).trans
        (finProdFinEquiv.trans (finCongr (by rw [Nat.mul_comm, h]))) := by rfl

@[simp]
lemma val_sectorPortEquiv {N_sec S_sec N_I : ℕ} (h : N_sec * S_sec = N_I)
    (r : Fin N_sec) (s : Fin S_sec) :
    (sectorPortEquiv h (r, s)).1 = r.1 + N_sec * s.1 := by rfl

@[simp]
lemma sectorPortEquiv_reflective {N_I : ℕ} (r : Fin N_I) (s : Fin 1) :
    sectorPortEquiv (Nat.mul_one N_I) (r, s) = r := by
  ext; rw [val_sectorPortEquiv, Fin.eq_zero s]; simp

/-- Channel submatrix `H_{IT,1}^{(s)}` from the transmitter to sector `s` of RIS `1`. -/
def txSectorBlock {N₁ S₁ N_I N_T : ℕ} (h₁ : N₁ * S₁ = N_I)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (s : Fin S₁) : Matrix (Fin N₁) (Fin N_T) ℂ :=
  colBlockEntry (H_IT_1.submatrix (sectorPortEquiv h₁) id) s

lemma txSectorBlock_def {N₁ S₁ N_I N_T : ℕ} (h₁ : N₁ * S₁ = N_I)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (s : Fin S₁) :
    txSectorBlock h₁ H_IT_1 s = colBlockEntry (H_IT_1.submatrix (sectorPortEquiv h₁) id) s := by rfl

@[simp]
lemma txSectorBlock_apply {N₁ S₁ N_I N_T : ℕ} (h₁ : N₁ * S₁ = N_I)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (s : Fin S₁) (r : Fin N₁) (c : Fin N_T) :
    txSectorBlock h₁ H_IT_1 s r c = H_IT_1 (sectorPortEquiv h₁ (r, s)) c := by rfl

/-- Channel submatrix `H_{RI,L}^{(s)}` from sector `s` of RIS `L` to the receiver. -/
def rxSectorBlock {N_L S_L N_I N_R : ℕ} (h_L : N_L * S_L = N_I)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (s : Fin S_L) : Matrix (Fin N_R) (Fin N_L) ℂ :=
  rowBlockEntry (H_RI_L.submatrix id (sectorPortEquiv h_L)) s

lemma rxSectorBlock_def {N_L S_L N_I N_R : ℕ} (h_L : N_L * S_L = N_I)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (s : Fin S_L) :
    rxSectorBlock h_L H_RI_L s = rowBlockEntry (H_RI_L.submatrix id (sectorPortEquiv h_L)) s := by
  rfl

@[simp]
lemma rxSectorBlock_apply {N_L S_L N_I N_R : ℕ} (h_L : N_L * S_L = N_I)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (s : Fin S_L) (r : Fin N_R) (c : Fin N_L) :
    rxSectorBlock h_L H_RI_L s r c = H_RI_L r (sectorPortEquiv h_L (c, s)) := by rfl

/-- Inter-RIS channel submatrix `H_{ℓ+1,ℓ}^{(t,s)}` from sector `s` of RIS `ℓ` to sector `t` of
RIS `ℓ + 1`. -/
def hopSectorBlock {N₂ S₂ N₁ S₁ N_I : ℕ} (h₂ : N₂ * S₂ = N_I) (h₁ : N₁ * S₁ = N_I)
    (H_step : Matrix (Fin N_I) (Fin N_I) ℂ) (t : Fin S₂) (s : Fin S₁) :
    Matrix (Fin N₂) (Fin N₁) ℂ :=
  sectorBlockEntry (H_step.submatrix (sectorPortEquiv h₂) (sectorPortEquiv h₁)) t s

lemma hopSectorBlock_def {N₂ S₂ N₁ S₁ N_I : ℕ} (h₂ : N₂ * S₂ = N_I) (h₁ : N₁ * S₁ = N_I)
    (H_step : Matrix (Fin N_I) (Fin N_I) ℂ) (t : Fin S₂) (s : Fin S₁) :
    hopSectorBlock h₂ h₁ H_step t s =
      sectorBlockEntry (H_step.submatrix (sectorPortEquiv h₂) (sectorPortEquiv h₁)) t s := by rfl

@[simp]
lemma hopSectorBlock_apply {N₂ S₂ N₁ S₁ N_I : ℕ} (h₂ : N₂ * S₂ = N_I) (h₁ : N₁ * S₁ = N_I)
    (H_step : Matrix (Fin N_I) (Fin N_I) ℂ) (t : Fin S₂) (s : Fin S₁) (r : Fin N₂) (c : Fin N₁) :
    hopSectorBlock h₂ h₁ H_step t s r c =
      H_step (sectorPortEquiv h₂ (r, t)) (sectorPortEquiv h₁ (c, s)) := by rfl

/-- RIS scattering submatrix `Θ_ℓ^{(t,s)}` from sector `s` to sector `t` of RIS `ℓ`. -/
def risSectorBlock {N_sec S_sec N_I : ℕ} (h : N_sec * S_sec = N_I)
    (Θ_ℓ : Matrix (Fin N_I) (Fin N_I) ℂ) (t s : Fin S_sec) : Matrix (Fin N_sec) (Fin N_sec) ℂ :=
  blockEntry (Θ_ℓ.submatrix (sectorPortEquiv h) (sectorPortEquiv h)) t s

lemma risSectorBlock_def {N_sec S_sec N_I : ℕ} (h : N_sec * S_sec = N_I)
    (Θ_ℓ : Matrix (Fin N_I) (Fin N_I) ℂ) (t s : Fin S_sec) :
    risSectorBlock h Θ_ℓ t s =
      blockEntry (Θ_ℓ.submatrix (sectorPortEquiv h) (sectorPortEquiv h)) t s := by rfl

@[simp]
lemma risSectorBlock_apply {N_sec S_sec N_I : ℕ} (h : N_sec * S_sec = N_I)
    (Θ_ℓ : Matrix (Fin N_I) (Fin N_I) ℂ) (t s : Fin S_sec) (r c : Fin N_sec) :
    risSectorBlock h Θ_ℓ t s r c =
      Θ_ℓ (sectorPortEquiv h (r, t)) (sectorPortEquiv h (c, s)) := by
  rw [risSectorBlock_def, blockEntry_apply, Matrix.submatrix_apply]

theorem submatrix_eq_colBlock_txSectorBlock {N₁ S₁ N_I N_T : ℕ} (h₁ : N₁ * S₁ = N_I)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) :
    H_IT_1.submatrix (sectorPortEquiv h₁) id = colBlock (txSectorBlock h₁ H_IT_1) := by
  ext ⟨r, s⟩ c; simp

theorem submatrix_eq_rowBlock_rxSectorBlock {N_L S_L N_I N_R : ℕ} (h_L : N_L * S_L = N_I)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) :
    H_RI_L.submatrix id (sectorPortEquiv h_L) = rowBlock (rxSectorBlock h_L H_RI_L) := by
  ext r ⟨c, s⟩; simp

theorem submatrix_eq_ofSectorBlocks_hopSectorBlock {N₂ S₂ N₁ S₁ N_I : ℕ}
    (h₂ : N₂ * S₂ = N_I) (h₁ : N₁ * S₁ = N_I) (H_step : Matrix (Fin N_I) (Fin N_I) ℂ) :
    H_step.submatrix (sectorPortEquiv h₂) (sectorPortEquiv h₁) =
      ofSectorBlocks (hopSectorBlock h₂ h₁ H_step) := by
  ext ⟨r, t⟩ ⟨c, s⟩; simp

theorem risSectorBlock_sub_one {N_sec S_sec N_I : ℕ} (h : N_sec * S_sec = N_I)
    (Θ_ℓ : Matrix (Fin N_I) (Fin N_I) ℂ) (t s : Fin S_sec) :
    risSectorBlock h (Θ_ℓ - 1) t s = risSectorBlock h Θ_ℓ t s - kroneckerDelta t s • 1 := by
  have hsub : (Θ_ℓ - 1).submatrix (sectorPortEquiv h) (sectorPortEquiv h) =
      Θ_ℓ.submatrix (sectorPortEquiv h) (sectorPortEquiv h) - 1 := by
    ext ⟨r, u⟩ ⟨c, v⟩
    simp [Matrix.one_apply, (sectorPortEquiv h).injective.eq_iff]
  rw [risSectorBlock_def, hsub, blockEntry_sub_one_eq_sub_kroneckerDelta, ← risSectorBlock_def]

@[simp]
theorem txSectorBlock_reflective {N_I N_T : ℕ}
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (s : Fin 1) :
    txSectorBlock (Nat.mul_one N_I) H_IT_1 s = H_IT_1 := by ext r c; simp

@[simp]
theorem rxSectorBlock_reflective {N_I N_R : ℕ}
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (s : Fin 1) :
    rxSectorBlock (Nat.mul_one N_I) H_RI_L s = H_RI_L := by ext r c; simp

@[simp]
theorem hopSectorBlock_reflective {N_I : ℕ}
    (H_step : Matrix (Fin N_I) (Fin N_I) ℂ) (t s : Fin 1) :
    hopSectorBlock (Nat.mul_one N_I) (Nat.mul_one N_I) H_step t s = H_step := by ext r c; simp

@[simp]
theorem risSectorBlock_reflective {N_I : ℕ}
    (Θ_ℓ : Matrix (Fin N_I) (Fin N_I) ℂ) (t s : Fin 1) :
    risSectorBlock (Nat.mul_one N_I) Θ_ℓ t s = Θ_ℓ := by ext r c; simp

end PortPartition

/-! ### Heterogeneous-Dimension Multi-Hop Cascade and Multi-Sector Channel Models -/

section MultiSectorCascade

/-- Recursive heterogeneous-dimension descending product
`(Hbar_hop (k - 1) * Φ (k - 1)) * ... * (Hbar_hop 0 * Φ 0)` across RISs with possibly distinct
per-sector element counts `N_S ℓ`. -/
def hetHopProd {L : ℕ} (hL : 1 ≤ L) {N_S : Fin L → ℕ}
    (Hbar_hop : (p : Fin (L - 1)) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)) ℂ)
    (Φ : (ℓ : Fin L) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ) :
    (k : ℕ) → (hk : k < L) → Matrix (Fin (N_S ⟨k, hk⟩)) (Fin (N_S ⟨0, hL⟩)) ℂ
  | 0, _ => 1
  | k + 1, hk1 =>
      (Hbar_hop ⟨k, Nat.lt_sub_of_add_lt hk1⟩ * Φ ⟨k, Nat.lt_of_succ_lt hk1⟩) *
        hetHopProd hL Hbar_hop Φ k (Nat.lt_of_succ_lt hk1)

@[simp]
lemma hetHopProd_zero {L : ℕ} (hL : 1 ≤ L) {N_S : Fin L → ℕ}
    (Hbar_hop : (p : Fin (L - 1)) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)) ℂ)
    (Φ : (ℓ : Fin L) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ) (hk : 0 < L) :
    hetHopProd hL Hbar_hop Φ 0 hk = 1 := by rfl

@[simp]
lemma hetHopProd_succ {L : ℕ} (hL : 1 ≤ L) {N_S : Fin L → ℕ}
    (Hbar_hop : (p : Fin (L - 1)) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)) ℂ)
    (Φ : (ℓ : Fin L) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ) (k : ℕ) (hk1 : k + 1 < L) :
    hetHopProd hL Hbar_hop Φ (k + 1) hk1 =
      (Hbar_hop ⟨k, Nat.lt_sub_of_add_lt hk1⟩ * Φ ⟨k, Nat.lt_of_succ_lt hk1⟩) *
        hetHopProd hL Hbar_hop Φ k (Nat.lt_of_succ_lt hk1) := by rfl

private lemma hetHopProd_congr {L : ℕ} (hL : 1 ≤ L) {N_S : Fin L → ℕ}
    (Hbar_hop : (p : Fin (L - 1)) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)) ℂ)
    {Φ₁ Φ₂ : (ℓ : Fin L) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ}
    (hΦ : ∀ ℓ : Fin L, Φ₁ ℓ = Φ₂ ℓ) (k : ℕ) (hk : k < L) :
    hetHopProd hL Hbar_hop Φ₁ k hk = hetHopProd hL Hbar_hop Φ₂ k hk := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hetHopProd_succ, hetHopProd_succ, hΦ, ih (Nat.lt_of_succ_lt hk)]

/-- General heterogeneous-dimension `L`-hop cascaded channel
`Hbar_RI_L * Φ (L - 1) * (∏_{p=L-2}^{0} Hbar_hop p * Φ p) * Hbar_IT_1`, supporting arbitrary
per-RIS sector sizes `N_S : Fin L → ℕ`. -/
def hetMultiHopChannel {L N_R N_T : ℕ} (hL : 1 ≤ L) {N_S : Fin L → ℕ}
    (Hbar_RI_L : Matrix (Fin N_R) (Fin (N_S ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)) ℂ)
    (Hbar_hop : (p : Fin (L - 1)) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)) ℂ)
    (Hbar_IT_1 : Matrix (Fin (N_S ⟨0, hL⟩)) (Fin N_T) ℂ)
    (Φ : (ℓ : Fin L) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ) :
    Matrix (Fin N_R) (Fin N_T) ℂ :=
  Hbar_RI_L * Φ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ *
    hetHopProd hL Hbar_hop Φ (L - 1) (Nat.sub_lt hL Nat.one_pos) * Hbar_IT_1

lemma hetMultiHopChannel_def {L N_R N_T : ℕ} (hL : 1 ≤ L) {N_S : Fin L → ℕ}
    (Hbar_RI_L : Matrix (Fin N_R) (Fin (N_S ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)) ℂ)
    (Hbar_hop : (p : Fin (L - 1)) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)) ℂ)
    (Hbar_IT_1 : Matrix (Fin (N_S ⟨0, hL⟩)) (Fin N_T) ℂ)
    (Φ : (ℓ : Fin L) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ) :
    hetMultiHopChannel hL Hbar_RI_L Hbar_hop Hbar_IT_1 Φ =
      Hbar_RI_L * Φ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ *
        hetHopProd hL Hbar_hop Φ (L - 1) (Nat.sub_lt hL Nat.one_pos) * Hbar_IT_1 := by rfl

lemma hetMultiHopChannel_congr {L N_R N_T : ℕ} (hL : 1 ≤ L) {N_S : Fin L → ℕ}
    (Hbar_RI_L : Matrix (Fin N_R) (Fin (N_S ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)) ℂ)
    (Hbar_hop : (p : Fin (L - 1)) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)) ℂ)
    (Hbar_IT_1 : Matrix (Fin (N_S ⟨0, hL⟩)) (Fin N_T) ℂ)
    {Φ₁ Φ₂ : (ℓ : Fin L) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ}
    (hΦ : ∀ ℓ : Fin L, Φ₁ ℓ = Φ₂ ℓ) :
    hetMultiHopChannel hL Hbar_RI_L Hbar_hop Hbar_IT_1 Φ₁ =
      hetMultiHopChannel hL Hbar_RI_L Hbar_hop Hbar_IT_1 Φ₂ := by
  rw [hetMultiHopChannel_def, hetMultiHopChannel_def, hΦ, hetHopProd_congr hL Hbar_hop hΦ]

/-- Single-RIS (`L = 1`) base case of `hetMultiHopChannel`. -/
@[simp]
theorem hetMultiHopChannel_one {N_R N_T : ℕ} {N_S : Fin 1 → ℕ}
    (Hbar_RI_1 : Matrix (Fin N_R) (Fin (N_S ⟨0, Nat.one_pos⟩)) ℂ)
    (Hbar_hop : (p : Fin 0) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le 1 1)⟩)) ℂ)
    (Hbar_IT_1 : Matrix (Fin (N_S ⟨0, Nat.one_pos⟩)) (Fin N_T) ℂ)
    (Φ : (ℓ : Fin 1) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ) :
    hetMultiHopChannel (le_refl 1) Hbar_RI_1 Hbar_hop Hbar_IT_1 Φ =
      Hbar_RI_1 * Φ ⟨0, Nat.one_pos⟩ * Hbar_IT_1 := by
  simp [hetMultiHopChannel_def]

/-- Outer recursion over RIS count (`m + 2` RISs in terms of the first `m + 1` RISs). -/
theorem hetMultiHopChannel_succ {m N_R N_T : ℕ} {N_S : Fin (m + 2) → ℕ}
    (Hbar_RI : Matrix (Fin N_R) (Fin (N_S ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)) ℂ)
    (Hbar_hop : (p : Fin (m + 1)) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le (m + 2) 1)⟩)) ℂ)
    (Hbar_IT_1 : Matrix (Fin (N_S ⟨0, Nat.succ_pos (m + 1)⟩)) (Fin N_T) ℂ)
    (Φ : (ℓ : Fin (m + 2)) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ) :
    hetMultiHopChannel (Nat.succ_pos (m + 1)) Hbar_RI Hbar_hop Hbar_IT_1 Φ =
      Hbar_RI * Φ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ *
        hetMultiHopChannel (Nat.succ_pos m)
          (N_S := fun ℓ ↦ N_S ⟨ℓ.1, Nat.lt_succ_of_lt ℓ.2⟩)
          (Hbar_hop ⟨m, Nat.lt_succ_self m⟩)
          (fun p ↦ Hbar_hop ⟨p.1, Nat.lt_succ_of_lt p.2⟩)
          Hbar_IT_1
          (fun ℓ ↦ Φ ⟨ℓ.1, Nat.lt_succ_of_lt ℓ.2⟩) := by
  have hprod : ∀ (k : ℕ) (hk : k < m + 1),
      hetHopProd (Nat.succ_pos (m + 1)) Hbar_hop Φ k (Nat.lt_succ_of_lt hk) =
        hetHopProd (Nat.succ_pos m) (N_S := fun ℓ ↦ N_S ⟨ℓ.1, Nat.lt_succ_of_lt ℓ.2⟩)
          (fun p ↦ Hbar_hop ⟨p.1, Nat.lt_succ_of_lt p.2⟩)
          (fun ℓ ↦ Φ ⟨ℓ.1, Nat.lt_succ_of_lt ℓ.2⟩) k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [hetHopProd_succ, hetHopProd_succ, ih (Nat.lt_of_succ_lt hk)]
  simp only [hetMultiHopChannel_def, Nat.succ_sub_one]
  rw [hetHopProd_succ, hprod m (Nat.lt_succ_self m)]
  simp only [Matrix.mul_assoc]
  rfl

/-- Physics-compliant multi-sector multi-RIS cascaded channel model: each RIS `ℓ` contributes
the active-sector operator `Θbar ℓ - δ_{s_D ℓ, s_A ℓ} I`. -/
def channelMultiSectorPhysics {L N_R N_T : ℕ} (hL : 1 ≤ L) {N_S S : Fin L → ℕ}
    (s_A s_D : (ℓ : Fin L) → Fin (S ℓ))
    (Hbar_RI_L : Matrix (Fin N_R) (Fin (N_S ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)) ℂ)
    (Hbar_hop : (p : Fin (L - 1)) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)) ℂ)
    (Hbar_IT_1 : Matrix (Fin (N_S ⟨0, hL⟩)) (Fin N_T) ℂ)
    (Θbar : (ℓ : Fin L) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ) :
    Matrix (Fin N_R) (Fin N_T) ℂ :=
  hetMultiHopChannel hL Hbar_RI_L Hbar_hop Hbar_IT_1
    (fun ℓ ↦ Θbar ℓ - kroneckerDelta (s_D ℓ) (s_A ℓ) • 1)

lemma channelMultiSectorPhysics_def {L N_R N_T : ℕ} (hL : 1 ≤ L) {N_S S : Fin L → ℕ}
    (s_A s_D : (ℓ : Fin L) → Fin (S ℓ))
    (Hbar_RI_L : Matrix (Fin N_R) (Fin (N_S ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)) ℂ)
    (Hbar_hop : (p : Fin (L - 1)) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)) ℂ)
    (Hbar_IT_1 : Matrix (Fin (N_S ⟨0, hL⟩)) (Fin N_T) ℂ)
    (Θbar : (ℓ : Fin L) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ) :
    channelMultiSectorPhysics hL s_A s_D Hbar_RI_L Hbar_hop Hbar_IT_1 Θbar =
      hetMultiHopChannel hL Hbar_RI_L Hbar_hop Hbar_IT_1
        (fun ℓ ↦ Θbar ℓ - kroneckerDelta (s_D ℓ) (s_A ℓ) • 1) := by rfl

/-- Widely used multi-sector multi-RIS cascaded channel model omitting RIS structural scattering
(each RIS `ℓ` contributes `Θbar ℓ`). -/
def channelMultiSectorWidelyUsed {L N_R N_T : ℕ} (hL : 1 ≤ L) {N_S : Fin L → ℕ}
    (Hbar_RI_L : Matrix (Fin N_R) (Fin (N_S ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)) ℂ)
    (Hbar_hop : (p : Fin (L - 1)) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)) ℂ)
    (Hbar_IT_1 : Matrix (Fin (N_S ⟨0, hL⟩)) (Fin N_T) ℂ)
    (Θbar : (ℓ : Fin L) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ) :
    Matrix (Fin N_R) (Fin N_T) ℂ :=
  hetMultiHopChannel hL Hbar_RI_L Hbar_hop Hbar_IT_1 Θbar

lemma channelMultiSectorWidelyUsed_def {L N_R N_T : ℕ} (hL : 1 ≤ L) {N_S : Fin L → ℕ}
    (Hbar_RI_L : Matrix (Fin N_R) (Fin (N_S ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)) ℂ)
    (Hbar_hop : (p : Fin (L - 1)) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)) ℂ)
    (Hbar_IT_1 : Matrix (Fin (N_S ⟨0, hL⟩)) (Fin N_T) ℂ)
    (Θbar : (ℓ : Fin L) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ) :
    channelMultiSectorWidelyUsed hL Hbar_RI_L Hbar_hop Hbar_IT_1 Θbar =
      hetMultiHopChannel hL Hbar_RI_L Hbar_hop Hbar_IT_1 Θbar := by rfl

/-- When all RISs share a uniform per-sector element count `M`, `hetHopProd` agrees directly with
the monoid descending product `descProd`. -/
lemma hetHopProd_uniform_eq_descProd {L M : ℕ} (hL : 1 ≤ L)
    (Hbar_hop : Fin (L - 1) → Matrix (Fin M) (Fin M) ℂ)
    (Φ : Fin L → Matrix (Fin M) (Fin M) ℂ) (k : ℕ) (hk : k < L) :
    hetHopProd (N_S := fun _ ↦ M) hL Hbar_hop Φ k hk =
      descProd (fun p ↦ if hp : p < L - 1 then
        Hbar_hop ⟨p, hp⟩ * Φ ⟨p, Nat.lt_of_lt_of_le hp (Nat.sub_le L 1)⟩ else 1) 0 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hklt : k < L - 1 := Nat.lt_sub_of_add_lt hk
    rw [hetHopProd_succ, ih (Nat.lt_of_succ_lt hk), descProd_succ_left]
    simp [hklt]

/-- Compatibility of `hetMultiHopChannel` with `channelWidelyUsed` under uniform sector size `M`. -/
theorem hetMultiHopChannel_uniform_eq_channelWidelyUsed {L N_R N_T M : ℕ} (hL : 1 ≤ L)
    (Hbar_RI_L : Matrix (Fin N_R) (Fin M) ℂ)
    (Hbar_hop : Fin (L - 1) → Matrix (Fin M) (Fin M) ℂ)
    (Hbar_IT_1 : Matrix (Fin M) (Fin N_T) ℂ)
    (Φ : Fin L → Matrix (Fin M) (Fin M) ℂ) :
    hetMultiHopChannel (N_S := fun _ ↦ M) hL Hbar_RI_L Hbar_hop Hbar_IT_1 Φ =
      channelWidelyUsed hL Hbar_RI_L Hbar_hop Hbar_IT_1 Φ := by
  rw [hetMultiHopChannel_def, channelWidelyUsed_def, hetHopProd_uniform_eq_descProd]

/-- Compatibility of `channelMultiSectorPhysics` with `channelWidelyUsed` when all RISs have
uniform sector size `N_S = fun _ ↦ M`. -/
theorem channelMultiSectorPhysics_uniform_eq_channelWidelyUsed {L N_R N_T M : ℕ} (hL : 1 ≤ L)
    {S : Fin L → ℕ} (s_A s_D : (ℓ : Fin L) → Fin (S ℓ))
    (Hbar_RI_L : Matrix (Fin N_R) (Fin M) ℂ)
    (Hbar_hop : Fin (L - 1) → Matrix (Fin M) (Fin M) ℂ)
    (Hbar_IT_1 : Matrix (Fin M) (Fin N_T) ℂ)
    (Θbar : Fin L → Matrix (Fin M) (Fin M) ℂ) :
    channelMultiSectorPhysics (N_S := fun _ ↦ M) hL s_A s_D Hbar_RI_L Hbar_hop Hbar_IT_1 Θbar =
      channelWidelyUsed hL Hbar_RI_L Hbar_hop Hbar_IT_1
        (fun ℓ ↦ Θbar ℓ - kroneckerDelta (s_D ℓ) (s_A ℓ) • 1) := by
  exact hetMultiHopChannel_uniform_eq_channelWidelyUsed hL Hbar_RI_L Hbar_hop Hbar_IT_1 _

/-- Compatibility of `channelMultiSectorWidelyUsed` with `channelWidelyUsed` when all RISs have
uniform sector size `N_S = fun _ ↦ M`. -/
theorem channelMultiSectorWidelyUsed_uniform_eq_channelWidelyUsed {L N_R N_T M : ℕ} (hL : 1 ≤ L)
    (Hbar_RI_L : Matrix (Fin N_R) (Fin M) ℂ)
    (Hbar_hop : Fin (L - 1) → Matrix (Fin M) (Fin M) ℂ)
    (Hbar_IT_1 : Matrix (Fin M) (Fin N_T) ℂ)
    (Θbar : Fin L → Matrix (Fin M) (Fin M) ℂ) :
    channelMultiSectorWidelyUsed (N_S := fun _ ↦ M) hL Hbar_RI_L Hbar_hop Hbar_IT_1 Θbar =
      channelWidelyUsed hL Hbar_RI_L Hbar_hop Hbar_IT_1 Θbar := by
  exact hetMultiHopChannel_uniform_eq_channelWidelyUsed hL Hbar_RI_L Hbar_hop Hbar_IT_1 Θbar

end MultiSectorCascade

/-! ### Reduction of `channelPhysics` to `channelMultiSectorPhysics` under Sector Isolation -/

section SectorIsolationReduction

private def singleSectorCol {m o n R : Type*} [DecidableEq o] [Zero R]
    (s₀ : o) (B : Matrix m n R) : Matrix (m × o) n R :=
  colBlock fun s ↦ if s = s₀ then B else 0

private def singleSectorRow {m n o R : Type*} [DecidableEq o] [Zero R]
    (s₀ : o) (B : Matrix m n R) : Matrix m (n × o) R :=
  rowBlock fun s ↦ if s = s₀ then B else 0

private lemma submatrix_mul_equiv {m m' p n q q' : Type*} [Fintype n] [Fintype p]
    (A : Matrix m p ℂ) (B : Matrix p q ℂ) (em : m' ≃ m) (ep : n ≃ p) (eqv : q' ≃ q) :
    (A * B).submatrix em eqv = A.submatrix em ep * B.submatrix ep eqv := by
  ext r c
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp ep (fun x ↦ A (em r) x * B x (eqv c))).symm

private lemma eq_singleSectorCol_of_isolated {N₁ S₁ N_T : ℕ}
    (M : Matrix (Fin N₁ × Fin S₁) (Fin N_T) ℂ) (s₀ : Fin S₁)
    (hiso : ∀ s : Fin S₁, s ≠ s₀ → colBlockEntry M s = 0) :
    M = singleSectorCol s₀ (colBlockEntry M s₀) := by
  ext ⟨r, s⟩ c
  by_cases hs : s = s₀
  · subst hs; simp [singleSectorCol]
  · simpa [singleSectorCol, hs] using congrFun (congrFun (hiso s hs) r) c

private lemma eq_singleSectorRow_of_isolated {N_R N_L S_L : ℕ}
    (M : Matrix (Fin N_R) (Fin N_L × Fin S_L) ℂ) (s₀ : Fin S_L)
    (hiso : ∀ s : Fin S_L, s ≠ s₀ → rowBlockEntry M s = 0) :
    M = singleSectorRow s₀ (rowBlockEntry M s₀) := by
  ext r ⟨c, s⟩
  by_cases hs : s = s₀
  · subst hs; simp [singleSectorRow]
  · simpa [singleSectorRow, hs] using congrFun (congrFun (hiso s hs) r) c

private lemma mul_singleSectorCol_isolated {N₂ S₂ N₁ S₁ N_T : ℕ}
    (H_step : Matrix (Fin N₂ × Fin S₂) (Fin N₁ × Fin S₁) ℂ)
    (M_Ψ : Matrix (Fin N₁ × Fin S₁) (Fin N₁ × Fin S₁) ℂ)
    (t_in : Fin S₂) (s_out s_in : Fin S₁) (X : Matrix (Fin N₁) (Fin N_T) ℂ)
    (hiso : ∀ (t : Fin S₂) (s : Fin S₁), (s ≠ s_out ∨ t ≠ t_in) →
      sectorBlockEntry H_step t s = 0) :
    H_step * M_Ψ * singleSectorCol s_in X =
      singleSectorCol t_in
        (sectorBlockEntry H_step t_in s_out * blockEntry M_Ψ s_out s_in * X) := by
  have hΨ : M_Ψ * singleSectorCol s_in X =
      colBlock fun s ↦ blockEntry M_Ψ s s_in * X := by
    ext ⟨r, s⟩ c
    simp only [singleSectorCol, Matrix.mul_apply, colBlock_apply, blockEntry_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single s_in]
    · simp
    · intro u _ hu; simp [hu]
    · intro hu; exact absurd (Finset.mem_univ s_in) hu
  rw [Matrix.mul_assoc, hΨ]
  ext ⟨r, t⟩ c
  simp only [Matrix.mul_apply, colBlock_apply, singleSectorCol]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  by_cases ht : t = t_in
  · subst ht
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single s_out]
    · simp only [colBlock_apply, ← sectorBlockEntry_apply]
      rw [← Matrix.mul_apply, Matrix.mul_assoc]
    · intro s _ hs
      have h0 : ∀ x : Fin N₁, H_step (r, t) (x, s) = 0 := fun x ↦
        congrFun (congrFun (hiso t s (Or.inl hs)) r) x
      simp [h0]
    · intro hs; exact absurd (Finset.mem_univ s_out) hs
  · simp only [ht, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have h0 : ∀ x : Fin N₁, H_step (r, t) (x, s) = 0 := fun x ↦
      congrFun (congrFun (hiso t s (Or.inr ht)) r) x
    simp [h0]

private lemma singleSectorRow_mul_singleSectorCol {N_R N_L S_L N_T : ℕ}
    (R_blk : Matrix (Fin N_R) (Fin N_L) ℂ)
    (M_Ψ : Matrix (Fin N_L × Fin S_L) (Fin N_L × Fin S_L) ℂ)
    (s_out s_in : Fin S_L) (X : Matrix (Fin N_L) (Fin N_T) ℂ) :
    singleSectorRow s_out R_blk * M_Ψ * singleSectorCol s_in X =
      R_blk * blockEntry M_Ψ s_out s_in * X := by
  rw [singleSectorRow, singleSectorCol, rowBlock_mul_matrix_mul_colBlock,
    Finset.sum_eq_single s_out]
  · rw [Finset.sum_eq_single s_in]
    · simp
    · intro j _ hj; simp [hj]
    · intro hj; exact absurd (Finset.mem_univ s_in) hj
  · intro i _ hi; simp [hi]
  · intro hi; exact absurd (Finset.mem_univ s_out) hi

/-- Master multi-sector reduction: under the sector-isolation conditions on `H_IT_1`, `H_RI_L`,
and `H_hop`, any uniform-port `channelWidelyUsed` cascade with RIS operators `Ψ ℓ` reduces to
`hetMultiHopChannel` on the active sector blocks. -/
theorem channelWidelyUsed_eq_hetMultiHopChannel {L N_R N_T N_I : ℕ} (hL : 1 ≤ L)
    {N_S S : Fin L → ℕ} (hdiv : ∀ ℓ : Fin L, N_S ℓ * S ℓ = N_I)
    (s_A s_D : (ℓ : Fin L) → Fin (S ℓ))
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Ψ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hIT : ∀ s : Fin (S ⟨0, hL⟩), s ≠ s_A ⟨0, hL⟩ →
      txSectorBlock (hdiv ⟨0, hL⟩) H_IT_1 s = 0)
    (hRI : ∀ s : Fin (S ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩),
      s ≠ s_D ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ →
      rxSectorBlock (hdiv ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) H_RI_L s = 0)
    (hhop : ∀ (p : Fin (L - 1)) (t : Fin (S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
      (s : Fin (S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)),
      (s ≠ s_D ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩ ∨
        t ≠ s_A ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩) →
      hopSectorBlock (hdiv ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩)
        (hdiv ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩) (H_hop p) t s = 0) :
    channelWidelyUsed hL H_RI_L H_hop H_IT_1 Ψ =
      hetMultiHopChannel hL
        (rxSectorBlock (hdiv ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) H_RI_L
          (s_D ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩))
        (fun p ↦ hopSectorBlock (hdiv ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩)
          (hdiv ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩) (H_hop p)
          (s_A ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩)
          (s_D ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩))
        (txSectorBlock (hdiv ⟨0, hL⟩) H_IT_1 (s_A ⟨0, hL⟩))
        (fun ℓ ↦ risSectorBlock (hdiv ℓ) (Ψ ℓ) (s_D ℓ) (s_A ℓ)) := by
  let e : (ℓ : Fin L) → Fin (N_S ℓ) × Fin (S ℓ) ≃ Fin N_I := fun ℓ ↦ sectorPortEquiv (hdiv ℓ)
  let last : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  let Hbar_RI := rxSectorBlock (hdiv last) H_RI_L (s_D last)
  let Hbar_hop : (p : Fin (L - 1)) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)) ℂ :=
    fun p ↦ hopSectorBlock (hdiv ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩)
      (hdiv ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩) (H_hop p)
      (s_A ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩)
      (s_D ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)
  let Hbar_IT := txSectorBlock (hdiv ⟨0, hL⟩) H_IT_1 (s_A ⟨0, hL⟩)
  let Φ : (ℓ : Fin L) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ :=
    fun ℓ ↦ risSectorBlock (hdiv ℓ) (Ψ ℓ) (s_D ℓ) (s_A ℓ)
  let g : ℕ → Matrix (Fin N_I) (Fin N_I) ℂ :=
    fun p ↦ if hp : p < L - 1 then
      H_hop ⟨p, hp⟩ * Ψ ⟨p, Nat.lt_of_lt_of_le hp (Nat.sub_le L 1)⟩ else 1
  have hprefix : ∀ (k : ℕ) (hk : k < L),
      (descProd g 0 k * H_IT_1).submatrix (e ⟨k, hk⟩) (Equiv.refl (Fin N_T)) =
        singleSectorCol (s_A ⟨k, hk⟩) (hetHopProd hL Hbar_hop Φ k hk * Hbar_IT) := by
    intro k hk
    induction k with
    | zero =>
      simp only [descProd_zero, Matrix.one_mul, hetHopProd_zero]
      exact eq_singleSectorCol_of_isolated
        (H_IT_1.submatrix (e ⟨0, hL⟩) (Equiv.refl (Fin N_T))) (s_A ⟨0, hL⟩) hIT
    | succ k ih =>
      have hk0 : k < L := Nat.lt_of_succ_lt hk
      have hp : k < L - 1 := Nat.lt_sub_of_add_lt hk
      have hstep_eq : descProd g 0 (k + 1) * H_IT_1 =
          H_hop ⟨k, hp⟩ * Ψ ⟨k, hk0⟩ * (descProd g 0 k * H_IT_1) := by
        rw [descProd_succ_left]
        simp only [zero_add, g, hp, ↓reduceDIte, Matrix.mul_assoc]
      rw [hstep_eq,
        submatrix_mul_equiv (H_hop ⟨k, hp⟩ * Ψ ⟨k, hk0⟩) (descProd g 0 k * H_IT_1)
          (e ⟨k + 1, hk⟩) (e ⟨k, hk0⟩) (Equiv.refl (Fin N_T)),
        submatrix_mul_equiv (H_hop ⟨k, hp⟩) (Ψ ⟨k, hk0⟩)
          (e ⟨k + 1, hk⟩) (e ⟨k, hk0⟩) (e ⟨k, hk0⟩),
        ih hk0,
        mul_singleSectorCol_isolated
          ((H_hop ⟨k, hp⟩).submatrix (e ⟨k + 1, hk⟩) (e ⟨k, hk0⟩))
          ((Ψ ⟨k, hk0⟩).submatrix (e ⟨k, hk0⟩) (e ⟨k, hk0⟩))
          (s_A ⟨k + 1, hk⟩) (s_D ⟨k, hk0⟩) (s_A ⟨k, hk0⟩)
          (hetHopProd hL Hbar_hop Φ k hk0 * Hbar_IT)
          (fun t s hts ↦ hhop ⟨k, hp⟩ t s hts)]
      simp only [hetHopProd_succ, Matrix.mul_assoc, Hbar_hop, Φ, hopSectorBlock_def,
        risSectorBlock_def, e]
  rw [channelWidelyUsed_def, Matrix.mul_assoc (H_RI_L * Ψ last),
      ← Matrix.submatrix_id_id ((H_RI_L * Ψ last) * (descProd g 0 (L - 1) * H_IT_1))]
  change ((H_RI_L * Ψ last) * (descProd g 0 (L - 1) * H_IT_1)).submatrix
      (Equiv.refl (Fin N_R)) (Equiv.refl (Fin N_T)) =
    hetMultiHopChannel hL Hbar_RI Hbar_hop Hbar_IT Φ
  rw [submatrix_mul_equiv (H_RI_L * Ψ last) (descProd g 0 (L - 1) * H_IT_1)
        (Equiv.refl (Fin N_R)) (e last) (Equiv.refl (Fin N_T)),
      submatrix_mul_equiv H_RI_L (Ψ last) (Equiv.refl (Fin N_R)) (e last) (e last),
      hprefix (L - 1) (Nat.sub_lt hL Nat.one_pos),
      eq_singleSectorRow_of_isolated
        (H_RI_L.submatrix (Equiv.refl (Fin N_R)) (e last)) (s_D last) hRI,
      singleSectorRow_mul_singleSectorCol, hetMultiHopChannel_def]
  simp only [Matrix.mul_assoc, Hbar_RI, rxSectorBlock_def, Equiv.coe_refl, Φ,
    risSectorBlock_def, e, last]

/-- Under multi-sector RIS port partitioning `N_S ℓ * S ℓ = N_I` and sector isolation of
`H_IT_1`, `H_RI_L`, and `H_hop`, the physics-compliant multi-hop channel `channelPhysics` reduces
to `channelMultiSectorPhysics` on the active sector blocks. -/
theorem channelPhysics_eq_channelMultiSectorPhysics {L N_R N_T N_I : ℕ} (hL : 1 ≤ L)
    {N_S S : Fin L → ℕ} (hdiv : ∀ ℓ : Fin L, N_S ℓ * S ℓ = N_I)
    (s_A s_D : (ℓ : Fin L) → Fin (S ℓ))
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hIT : ∀ s : Fin (S ⟨0, hL⟩), s ≠ s_A ⟨0, hL⟩ →
      txSectorBlock (hdiv ⟨0, hL⟩) H_IT_1 s = 0)
    (hRI : ∀ s : Fin (S ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩),
      s ≠ s_D ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ →
      rxSectorBlock (hdiv ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) H_RI_L s = 0)
    (hhop : ∀ (p : Fin (L - 1)) (t : Fin (S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
      (s : Fin (S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)),
      (s ≠ s_D ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩ ∨
        t ≠ s_A ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩) →
      hopSectorBlock (hdiv ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩)
        (hdiv ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩) (H_hop p) t s = 0) :
    channelPhysics hL H_RI_L H_hop H_IT_1 Θ =
      channelMultiSectorPhysics hL s_A s_D
        (rxSectorBlock (hdiv ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) H_RI_L
          (s_D ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩))
        (fun p ↦ hopSectorBlock (hdiv ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩)
          (hdiv ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩) (H_hop p)
          (s_A ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩)
          (s_D ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩))
        (txSectorBlock (hdiv ⟨0, hL⟩) H_IT_1 (s_A ⟨0, hL⟩))
        (fun ℓ ↦ risSectorBlock (hdiv ℓ) (Θ ℓ) (s_D ℓ) (s_A ℓ)) := by
  rw [channelPhysics_eq_channelWidelyUsed_sub_one,
    channelWidelyUsed_eq_hetMultiHopChannel hL hdiv s_A s_D H_RI_L H_hop H_IT_1
      (fun ℓ ↦ Θ ℓ - 1) hIT hRI hhop,
    channelMultiSectorPhysics_def]
  exact hetMultiHopChannel_congr hL _ _ _ fun ℓ ↦
    risSectorBlock_sub_one (hdiv ℓ) (Θ ℓ) (s_D ℓ) (s_A ℓ)

/-- Under the same multi-sector RIS port partitioning and sector isolation, the widely used
multi-hop channel `channelWidelyUsed` reduces to `channelMultiSectorWidelyUsed` on the active
sector blocks. -/
theorem channelWidelyUsed_eq_channelMultiSectorWidelyUsed {L N_R N_T N_I : ℕ} (hL : 1 ≤ L)
    {N_S S : Fin L → ℕ} (hdiv : ∀ ℓ : Fin L, N_S ℓ * S ℓ = N_I)
    (s_A s_D : (ℓ : Fin L) → Fin (S ℓ))
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hIT : ∀ s : Fin (S ⟨0, hL⟩), s ≠ s_A ⟨0, hL⟩ →
      txSectorBlock (hdiv ⟨0, hL⟩) H_IT_1 s = 0)
    (hRI : ∀ s : Fin (S ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩),
      s ≠ s_D ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ →
      rxSectorBlock (hdiv ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) H_RI_L s = 0)
    (hhop : ∀ (p : Fin (L - 1)) (t : Fin (S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
      (s : Fin (S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)),
      (s ≠ s_D ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩ ∨
        t ≠ s_A ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩) →
      hopSectorBlock (hdiv ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩)
        (hdiv ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩) (H_hop p) t s = 0) :
    channelWidelyUsed hL H_RI_L H_hop H_IT_1 Θ =
      channelMultiSectorWidelyUsed hL
        (rxSectorBlock (hdiv ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) H_RI_L
          (s_D ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩))
        (fun p ↦ hopSectorBlock (hdiv ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩)
          (hdiv ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩) (H_hop p)
          (s_A ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩)
          (s_D ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩))
        (txSectorBlock (hdiv ⟨0, hL⟩) H_IT_1 (s_A ⟨0, hL⟩))
        (fun ℓ ↦ risSectorBlock (hdiv ℓ) (Θ ℓ) (s_D ℓ) (s_A ℓ)) := by
  rw [channelMultiSectorWidelyUsed_def]
  exact channelWidelyUsed_eq_hetMultiHopChannel hL hdiv s_A s_D H_RI_L H_hop H_IT_1 Θ hIT hRI hhop

end SectorIsolationReduction

/-! ### Reflective, Hybrid, and Transmissive Operating Modes -/

section OperatingModes

/-- For a reflective RIS (`S ℓ = 1`), the departure and arrival sectors necessarily coincide. -/
theorem sector_eq_of_reflective_ris {S_sec : ℕ} (hS : S_sec = 1) (s_A s_D : Fin S_sec) :
    s_D = s_A := by ext; omega

/-- In reflective operating mode (`s_D = s_A`), the active-sector RIS factor is `Θbar - I`,
retaining RIS structural scattering. -/
theorem activeSectorFactor_of_reflective_mode {N_sec S_sec : ℕ}
    (Θbar : Matrix (Fin N_sec) (Fin N_sec) ℂ) {s_A s_D : Fin S_sec} (hrefl : s_D = s_A) :
    Θbar - kroneckerDelta s_D s_A • (1 : Matrix (Fin N_sec) (Fin N_sec) ℂ) = Θbar - 1 := by
  rw [hrefl, kroneckerDelta_self, one_smul]

/-- For a reflective RIS (`S_sec = 1`), the active-sector RIS factor is automatically `Θbar - I`. -/
theorem activeSectorFactor_of_reflective_ris {N_sec S_sec : ℕ} (hS : S_sec = 1)
    (Θbar : Matrix (Fin N_sec) (Fin N_sec) ℂ) (s_A s_D : Fin S_sec) :
    Θbar - kroneckerDelta s_D s_A • (1 : Matrix (Fin N_sec) (Fin N_sec) ℂ) = Θbar - 1 := by
  exact activeSectorFactor_of_reflective_mode Θbar (sector_eq_of_reflective_ris hS s_A s_D)

/-- In transmissive operating mode (`s_A ≠ s_D`), the Kronecker-delta term vanishes and the
active-sector RIS factor simplifies to `Θbar` without structural scattering. -/
theorem activeSectorFactor_of_transmissive_mode {N_sec S_sec : ℕ}
    (Θbar : Matrix (Fin N_sec) (Fin N_sec) ℂ) {s_A s_D : Fin S_sec} (htrans : s_A ≠ s_D) :
    Θbar - kroneckerDelta s_D s_A • (1 : Matrix (Fin N_sec) (Fin N_sec) ℂ) = Θbar := by
  rw [kroneckerDelta_of_ne htrans.symm, zero_smul, sub_zero]

/-- Operating a RIS in transmissive mode (`s_A ≠ s_D`) requires at least two sectors (`2 ≤ S_sec`),
i.e., a hybrid (`S_sec = 2`) or multi-sector (`S_sec ≥ 2`) RIS. -/
theorem two_le_sectors_of_transmissive {S_sec : ℕ} {s_A s_D : Fin S_sec} (htrans : s_A ≠ s_D) :
    2 ≤ S_sec := by
  have hval : s_A.1 ≠ s_D.1 := fun h ↦ htrans (Fin.ext h)
  omega

/-- Operating-mode dichotomy for any hybrid (`S_sec = 2`) or multi-sector RIS: the active-sector
scattering factor is either `Θbar - I` (reflective mode, `s_D = s_A`) or `Θbar` (transmissive mode,
`s_A ≠ s_D`). -/
theorem multiSector_mode_dichotomy {N_sec S_sec : ℕ}
    (Θbar : Matrix (Fin N_sec) (Fin N_sec) ℂ) (s_A s_D : Fin S_sec) :
    (s_D = s_A ∧
      Θbar - kroneckerDelta s_D s_A • (1 : Matrix (Fin N_sec) (Fin N_sec) ℂ) = Θbar - 1) ∨
    (s_A ≠ s_D ∧
      Θbar - kroneckerDelta s_D s_A • (1 : Matrix (Fin N_sec) (Fin N_sec) ℂ) = Θbar) := by
  by_cases h : s_D = s_A
  · exact Or.inl ⟨h, activeSectorFactor_of_reflective_mode Θbar h⟩
  · exact Or.inr ⟨Ne.symm h, activeSectorFactor_of_transmissive_mode Θbar (Ne.symm h)⟩

/-- When every RIS operates in reflective mode (`s_D ℓ = s_A ℓ` for all `ℓ`),
`channelMultiSectorPhysics` reduces to `hetMultiHopChannel` with shifted factors `Θbar ℓ - 1`. -/
theorem channelMultiSectorPhysics_eq_of_all_reflective_mode {L N_R N_T : ℕ} (hL : 1 ≤ L)
    {N_S S : Fin L → ℕ} (s_A s_D : (ℓ : Fin L) → Fin (S ℓ))
    (Hbar_RI_L : Matrix (Fin N_R) (Fin (N_S ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)) ℂ)
    (Hbar_hop : (p : Fin (L - 1)) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)) ℂ)
    (Hbar_IT_1 : Matrix (Fin (N_S ⟨0, hL⟩)) (Fin N_T) ℂ)
    (Θbar : (ℓ : Fin L) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ)
    (hrefl : ∀ ℓ : Fin L, s_D ℓ = s_A ℓ) :
    channelMultiSectorPhysics hL s_A s_D Hbar_RI_L Hbar_hop Hbar_IT_1 Θbar =
      hetMultiHopChannel hL Hbar_RI_L Hbar_hop Hbar_IT_1 (fun ℓ ↦ Θbar ℓ - 1) := by
  rw [channelMultiSectorPhysics_def]
  exact hetMultiHopChannel_congr hL Hbar_RI_L Hbar_hop Hbar_IT_1 fun ℓ ↦
    activeSectorFactor_of_reflective_mode (Θbar ℓ) (hrefl ℓ)

/-- When all `L` RISs are reflective (`∀ ℓ, S ℓ = 1`) with `N_I` elements each,
`channelMultiSectorPhysics` recovers `channelPhysics` unconditionally. -/
theorem channelMultiSectorPhysics_eq_channelPhysics_of_all_reflective
    {L N_R N_T N_I : ℕ} (hL : 1 ≤ L) {S : Fin L → ℕ} (hS : ∀ ℓ : Fin L, S ℓ = 1)
    (s_A s_D : (ℓ : Fin L) → Fin (S ℓ))
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    channelMultiSectorPhysics (N_S := fun _ ↦ N_I) hL s_A s_D H_RI_L H_hop H_IT_1 Θ =
      channelPhysics hL H_RI_L H_hop H_IT_1 Θ := by
  rw [channelMultiSectorPhysics_eq_of_all_reflective_mode hL s_A s_D H_RI_L H_hop H_IT_1 Θ
    (fun ℓ ↦ sector_eq_of_reflective_ris (hS ℓ) (s_A ℓ) (s_D ℓ)),
    hetMultiHopChannel_uniform_eq_channelWidelyUsed,
    ← channelPhysics_eq_channelWidelyUsed_sub_one]

/-- Coincidence theorem in transmissive mode: when all `L` RISs operate in transmissive mode
(`∀ ℓ, s_A ℓ ≠ s_D ℓ`), RIS structural scattering does not reach the departure sectors and the
physics-compliant model `channelMultiSectorPhysics` coincides with the widely used model
`channelMultiSectorWidelyUsed`. -/
theorem channelMultiSectorPhysics_eq_widelyUsed_of_transmissive
    {L N_R N_T : ℕ} (hL : 1 ≤ L) {N_S S : Fin L → ℕ}
    (s_A s_D : (ℓ : Fin L) → Fin (S ℓ))
    (Hbar_RI_L : Matrix (Fin N_R) (Fin (N_S ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)) ℂ)
    (Hbar_hop : (p : Fin (L - 1)) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le L 1)⟩)) ℂ)
    (Hbar_IT_1 : Matrix (Fin (N_S ⟨0, hL⟩)) (Fin N_T) ℂ)
    (Θbar : (ℓ : Fin L) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ)
    (htrans : ∀ ℓ : Fin L, s_A ℓ ≠ s_D ℓ) :
    channelMultiSectorPhysics hL s_A s_D Hbar_RI_L Hbar_hop Hbar_IT_1 Θbar =
      channelMultiSectorWidelyUsed hL Hbar_RI_L Hbar_hop Hbar_IT_1 Θbar := by
  rw [channelMultiSectorPhysics_def, channelMultiSectorWidelyUsed_def]
  exact hetMultiHopChannel_congr hL Hbar_RI_L Hbar_hop Hbar_IT_1 fun ℓ ↦
    activeSectorFactor_of_transmissive_mode (Θbar ℓ) (htrans ℓ)

/-- Explicit two-RIS (`L = 2`) formula for `channelMultiSectorPhysics` with arbitrary
(possibly heterogeneous) per-sector element counts `N_S 0` and `N_S 1`, e.g., mixing a reflective
RIS (`S 0 = 1, N_S 0 = N_I`) with a hybrid RIS (`S 1 = 2, N_S 1 = N_I / 2`). -/
theorem channelMultiSectorPhysics_two_ris {N_R N_T : ℕ} {N_S S : Fin 2 → ℕ}
    (s_A s_D : (ℓ : Fin 2) → Fin (S ℓ))
    (Hbar_RI_2 : Matrix (Fin N_R) (Fin (N_S ⟨1, Nat.one_lt_two⟩)) ℂ)
    (Hbar_hop : (p : Fin 1) →
      Matrix (Fin (N_S ⟨p.1 + 1, Nat.add_lt_of_lt_sub p.2⟩))
        (Fin (N_S ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le 2 1)⟩)) ℂ)
    (Hbar_IT_1 : Matrix (Fin (N_S ⟨0, Nat.zero_lt_two⟩)) (Fin N_T) ℂ)
    (Θbar : (ℓ : Fin 2) → Matrix (Fin (N_S ℓ)) (Fin (N_S ℓ)) ℂ) :
    channelMultiSectorPhysics (Nat.le_add_left 1 1) s_A s_D Hbar_RI_2 Hbar_hop Hbar_IT_1 Θbar =
      Hbar_RI_2 * (Θbar ⟨1, Nat.one_lt_two⟩ -
        kroneckerDelta (s_D ⟨1, Nat.one_lt_two⟩) (s_A ⟨1, Nat.one_lt_two⟩) • 1) *
        Hbar_hop ⟨0, Nat.one_pos⟩ *
        (Θbar ⟨0, Nat.zero_lt_two⟩ -
          kroneckerDelta (s_D ⟨0, Nat.zero_lt_two⟩) (s_A ⟨0, Nat.zero_lt_two⟩) • 1) *
        Hbar_IT_1 := by
  simp [channelMultiSectorPhysics_def, hetMultiHopChannel_def, Matrix.mul_assoc]

end OperatingModes

end Papers.arxiv_2411_06309
