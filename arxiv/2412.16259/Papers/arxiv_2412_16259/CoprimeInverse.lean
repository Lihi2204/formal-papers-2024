module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian M. Musson, "Young diagrams, deformed
   Calogero-Moser systems and Cayley graphs", arXiv:2412.16259 (v1),
   https://arxiv.org/abs/2412.16259. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16259.SergeevVeselovAction

/-!
# Coprime Converse Lemmas, Descending Path Inverse $a(\Lambda)$, and Rotation Identities

This module formalizes Subsections 3.4 and 3.5 of Ian M. Musson,
*Young diagrams, deformed Calogero-Moser systems and Cayley graphs* (`arXiv:2412.16259v1`):

1. **Converse to Lemma `\ref{abc}` and exceptional cases** (Subsubsection 3.4.1 `\label{spc}`):
   when $\gcd(n, m) = 1$, characterization of $x(\lambda) \in \Pi_\alpha$ (Lemma `\ref{c1}`) and
   $x(\lambda) \in \Pi_{-\alpha}$ (Lemma `\ref{c2}`).
2. **Comparison of $A(\Lambda)$ and $A(\Lambda^*)$** (Subsubsection 3.4.2 `\label{spd}`):
   new zero entries in the same row (Lemma `\ref{obc}`) or same column (Lemma `\ref{pbc}`)
   after adding an outer corner $\alpha$.
3. **Descending path support $Z(\Lambda)$ and left inverse $a(\Lambda)$**
   (Subsubsection 3.4.3 `\label{daa}`):
   outer-corner recurrence for $z(\lambda^*)$ (Lemma `\ref{le7}`), zero-support recurrence for
   $Z(\Lambda^*)$ (Lemma `\ref{le1}`), equivariance $a(\Lambda^*) = \lambda^*$ (Lemma `\ref{Th1}`),
   and the left-inverse identity $a(x(\lambda)) = \lambda$ for $\lambda \subsetneq \mathbf{R}$
   (Corollary `\ref{ch1}`).
4. **Comparison of $x(\lambda)$, $x(\lambda^{-_\mathtt{r}})$, and $x(\lambda^{-_\mathtt{c}})$**
   (Subsection 3.5 `\label{rtn}`):
   the rotation identities $x(\lambda^{-_\mathtt{r}}) + \mathbf{m} = \nu(x(\lambda))$
   (`\eqref{e67k}`) and $x(\lambda^{-_\mathtt{c}}) + \mathbf{n} = \eta(x(\lambda))$
   (`\eqref{e67z}`).

## Main declarations

- `Papers.arxiv_2412_16259.partToSuperVec_mem_svHyperplane_pos_iff` (Lemma `\ref{c1}`).
- `Papers.arxiv_2412_16259.partToSuperVec_mem_svHyperplane_neg_iff` (Lemma `\ref{c2}`).
- `Papers.arxiv_2412_16259.svStep_row_zero_cases` (Lemma `\ref{obc}`),
  `Papers.arxiv_2412_16259.svStep_col_zero_cases` (Lemma `\ref{pbc}`).
- `Papers.arxiv_2412_16259.outerCornerSet`, `Papers.arxiv_2412_16259.zeroEntrySet`,
  `Papers.arxiv_2412_16259.leftInvPart`, `Papers.arxiv_2412_16259.zeroSupportSet`.
- `Papers.arxiv_2412_16259.outerCornerSet_addCorner` (Lemma `\ref{le7}`),
  `Papers.arxiv_2412_16259.zeroSupportSet_svStep` (Lemma `\ref{le1}`),
  `Papers.arxiv_2412_16259.leftInvPart_svStep` (Lemma `\ref{Th1}`),
  `Papers.arxiv_2412_16259.leftInvPart_partToSuperVec` (Corollary `\ref{ch1}`).
- `Papers.arxiv_2412_16259.partToSuperVec_rowDel` (`\eqref{e67k}`),
  `Papers.arxiv_2412_16259.partToSuperVec_colDel` (`\eqref{e67z}`).

## Source correspondence

- `main.tex` (`arXiv:2412.16259v1`, Subsection 3.4 `\label{cpc}`,
  Subsection 3.5 `\label{rtn}`, Lemmas `\ref{c1}`, `\ref{c2}`, `\ref{obc}`, `\ref{pbc}`,
  `\ref{le1}`, `\ref{le7}`, `\ref{Th1}`, Corollary `\ref{ch1}`, Equations `\eqref{e67k}`,
  `\eqref{e67z}`).
-/

@[expose] public section

namespace Papers.arxiv_2412_16259

open CategoryTheory LieSuperalgebra

section CoprimeConverse

/-- For $0 < n$, $0 < m$, and $\gcd(n, m) = 1$, $x(\lambda) \in \Pi_{\varepsilon_i - \delta_j}$
if and only if either $(i, j)$ is an outer corner of $\lambda$, or $i = n - 1$, $j = 0$
(`0`-indexed), $\lambda$ has a full first row (`IsRowFull`), and $\lambda$ has a full first
column (`IsColFull`). -/
theorem partToSuperVec_mem_svHyperplane_pos_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (lam : RectPartition n m) (i : Fin n) (j : Fin m) :
    partToSuperVec lam ∈ svHyperplane n m (IsoRoot.pos i j) ↔
      lam.IsOuterCorner i j ∨
        (i.1 = n - 1 ∧ j.1 = 0 ∧ lam.IsRowFull hn ∧ lam.IsColFull hm) := by
  constructor
  · intro hmem
    simp only [svHyperplane_def, IsoRoot.pos_def, ↓reduceIte, Set.mem_ofPred_eq, superForm_root_eq,
      partToSuperVec_def] at hmem
    let u : ℤ := (lam.parts i.rev : ℤ) - (j.1 : ℤ)
    let v : ℤ := ((RectPartition.conjPart lam).parts j : ℤ) + (i.1 : ℤ) + 1 - (n : ℤ)
    have heq_mul : (n : ℤ) * u = (m : ℤ) * v := by
      simp only [u, v]
      linarith
    have hm_dvd : (m : ℤ) ∣ u :=
      (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_right ⟨v, by linarith [heq_mul]⟩
    obtain ⟨q, hq⟩ := hm_dvd
    have hu_bounds : -(m : ℤ) < u ∧ u ≤ (m : ℤ) := by
      have hp := lam.le_cols i.rev
      have hj := j.2
      dsimp only [u]
      omega
    have hq_cases : q = 0 ∨ q = 1 := by
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
      have h1 : q * (m : ℤ) ≤ 1 * (m : ℤ) := by linarith
      have h2 : (-1) * (m : ℤ) < q * (m : ℤ) := by linarith
      have hq_le : q ≤ 1 := le_of_mul_le_mul_right h1 (by positivity)
      have hq_gt : -1 < q := lt_of_mul_lt_mul_right h2 (by positivity)
      omega
    rcases hq_cases with rfl | rfl
    · left
      have hu0 : u = 0 := by linarith
      have hv0 : v = 0 := by
        have hmv : (m : ℤ) * v = 0 := by rw [hq] at heq_mul; linarith
        exact (mul_eq_zero.mp hmv).resolve_left (by positivity)
      dsimp only [u, v] at hu0 hv0
      refine ⟨by omega, ?_⟩
      have hi := i.2
      omega
    · right
      have hum : u = (m : ℤ) := by linarith
      have hvn : v = (n : ℤ) := by
        have hmv : (m : ℤ) * v = (m : ℤ) * (n : ℤ) := by rw [hq] at heq_mul; linarith
        exact mul_left_cancel₀ (by positivity) hmv
      dsimp only [u, v] at hum hvn
      have hp := lam.le_cols i.rev
      have hc := (RectPartition.conjPart lam).le_cols j
      have hi := i.2
      have hj := j.2
      have hj0 : j.1 = 0 := by omega
      have hi_n1 : i.1 = n - 1 := by omega
      have hrev_i : i.rev = ⟨0, hn⟩ := by
        ext; simp [Fin.val_rev, hi_n1]; omega
      have hj_eq : j = ⟨0, hm⟩ := Fin.ext hj0
      refine ⟨hi_n1, hj0, ?_, ?_⟩
      · simp only [RectPartition.IsRowFull_def]
        rw [← hrev_i]
        omega
      · simp only [RectPartition.IsColFull_def]
        rw [← hj_eq]
        omega
  · rintro (houter | ⟨hi, hj, hrow, hcol⟩)
    · exact partToSuperVec_mem_svHyperplane_of_outer houter
    · simp only [svHyperplane_def, IsoRoot.pos_def, ↓reduceIte, Set.mem_ofPred_eq,
      superForm_root_eq,
        partToSuperVec_def]
      have hrev_i : i.rev = ⟨0, hn⟩ := by ext; simp [Fin.val_rev, hi]; omega
      have hj_eq : j = ⟨0, hm⟩ := Fin.ext hj
      have hp : lam.parts i.rev = m := by rw [hrev_i]; exact hrow
      have hc : (RectPartition.conjPart lam).parts j = n := by rw [hj_eq]; exact hcol
      rw [hp, hc, hi, hj]
      have hn1 : 1 ≤ n := hn
      push_cast [hn1]
      ring

/-- For $0 < n$, $0 < m$, and $\gcd(n, m) = 1$,
$x(\lambda) \in \Pi_{-(\varepsilon_i - \delta_j)}$ if and only if either $(i, j)$ is an inner
corner of $\lambda$, or $i = 0$, $j = m - 1$ (`0`-indexed), $\lambda$ has an empty last row, and
$\lambda$ has an empty last column. -/
theorem partToSuperVec_mem_svHyperplane_neg_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (lam : RectPartition n m) (i : Fin n) (j : Fin m) :
    partToSuperVec lam ∈ svHyperplane n m (IsoRoot.neg i j) ↔
      lam.IsInnerCorner i j ∨
        (i.1 = 0 ∧ j.1 = m - 1 ∧ lam.IsRowEmpty hn ∧ lam.IsColEmpty hm) := by
  constructor
  · intro hmem
    simp only [svHyperplane_def, IsoRoot.neg_def, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
      superForm_root_eq, partToSuperVec_def] at hmem
    let u : ℤ := (lam.parts i.rev : ℤ) - ((j.1 : ℤ) + 1)
    let v : ℤ := ((RectPartition.conjPart lam).parts j : ℤ) + (i.1 : ℤ) - (n : ℤ)
    have heq_mul : (n : ℤ) * u = (m : ℤ) * v := by
      simp only [u, v]
      linarith
    have hm_dvd : (m : ℤ) ∣ u :=
      (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_right ⟨v, by linarith [heq_mul]⟩
    obtain ⟨q, hq⟩ := hm_dvd
    have hu_bounds : -(m : ℤ) ≤ u ∧ u < (m : ℤ) := by
      have hp := lam.le_cols i.rev
      have hj := j.2
      dsimp only [u]
      omega
    have hq_cases : q = 0 ∨ q = -1 := by
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
      have h1 : q * (m : ℤ) < 1 * (m : ℤ) := by linarith
      have h2 : (-1) * (m : ℤ) ≤ q * (m : ℤ) := by linarith
      have hq_lt : q < 1 := lt_of_mul_lt_mul_right h1 (by positivity)
      have hq_ge : -1 ≤ q := le_of_mul_le_mul_right h2 (by positivity)
      omega
    rcases hq_cases with rfl | rfl
    · left
      have hu0 : u = 0 := by linarith
      have hv0 : v = 0 := by
        have hmv : (m : ℤ) * v = 0 := by rw [hq] at heq_mul; linarith
        exact (mul_eq_zero.mp hmv).resolve_left (by positivity)
      dsimp only [u, v] at hu0 hv0
      refine ⟨by omega, ?_⟩
      have hi := i.2
      omega
    · right
      have hum : u = -(m : ℤ) := by linarith
      have hvn : v = -(n : ℤ) := by
        have hmv : (m : ℤ) * v = (m : ℤ) * (-(n : ℤ)) := by rw [hq] at heq_mul; linarith
        exact mul_left_cancel₀ (by positivity) hmv
      dsimp only [u, v] at hum hvn
      have hj := j.2
      have hi := i.2
      have hi0 : i.1 = 0 := by omega
      have hj_m1 : j.1 = m - 1 := by omega
      have hrev_i : i.rev = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
        ext; simp [Fin.val_rev, hi0]
      have hj_eq : j = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := Fin.ext hj_m1
      refine ⟨hi0, hj_m1, ?_, ?_⟩
      · rw [RectPartition.isRowEmpty_iff_parts, ← hrev_i]
        omega
      · simp only [RectPartition.IsColEmpty_def]
        rw [← hj_eq]
        omega
  · rintro (hinner | ⟨hi, hj, hrow, hcol⟩)
    · exact partToSuperVec_mem_svHyperplane_of_inner hinner
    · simp only [svHyperplane_def, IsoRoot.neg_def, Bool.false_eq_true, ↓reduceIte,
      Set.mem_ofPred_eq,
        superForm_root_eq, partToSuperVec_def]
      have hrev_i : i.rev = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; simp [Fin.val_rev, hi]
      have hj_eq : j = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := Fin.ext hj
      have hp : lam.parts i.rev = 0 := by rw [hrev_i]; exact hrow
      have hc : (RectPartition.conjPart lam).parts j = 0 := by rw [hj_eq]; exact hcol
      rw [hp, hc, hi, hj]
      have hm1 : 1 ≤ m := hm
      push_cast [hm1]
      ring

/-- When $0 < n$, $0 < m$, $\gcd(n, m) = 1$, and $(i, j)$ is an outer corner of $\lambda$, any
$k \neq j$ with $\tau_{\varepsilon_i - \delta_j}(x(\lambda)) \in \Pi_{\varepsilon_i - \delta_k}$
satisfies either $k = j + 1$ with $\lambda'_j = \lambda'_k$, or $(i, j, k) = (n - 1, m - 1, 0)$
(`0`-indexed) with $\lambda'_0 = n$, $\lambda'_{m-1} = 0$, and $\lambda^*$ having full first
row and full first column. -/
theorem svStep_row_zero_cases {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {lam : RectPartition n m}
    {i : Fin n} {j k : Fin m} (houter : lam.IsOuterCorner i j) (hk : k ≠ j)
    (hmem : svStep (IsoRoot.pos i j) (partToSuperVec lam) ∈
      svHyperplane n m (IsoRoot.pos i k)) :
    (k.1 = j.1 + 1 ∧ (RectPartition.conjPart lam).parts j = (RectPartition.conjPart lam).parts k) ∨
      (i.1 = n - 1 ∧ j.1 = m - 1 ∧ k.1 = 0 ∧
        (RectPartition.conjPart lam).parts ⟨0, hm⟩ = n ∧
        (RectPartition.conjPart lam).parts ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = 0 ∧
        (lam.addCorner i j).IsRowFull hn ∧ (lam.addCorner i j).IsColFull hm) := by
  have h0 := partToSuperVec_mem_svHyperplane_of_outer houter
  have heps : (svStep (IsoRoot.pos i j) (partToSuperVec lam)).1 i =
      (partToSuperVec lam).1 i + (n : ℤ) := by
    simp [svStep_def, svRootVec_def, IsoRoot.pos_def]
  have hdelta : (svStep (IsoRoot.pos i j) (partToSuperVec lam)).2 k =
      (partToSuperVec lam).2 k := by
    simp [svStep_def, svRootVec_def, IsoRoot.pos_def, hk]
  simp only [svHyperplane_def, Set.mem_ofPred_eq, IsoRoot.pos_def] at h0 hmem
  simp only [superForm_root_eq, ↓reduceIte] at h0 hmem
  have hmem' : (partToSuperVec lam).1 i + (n : ℤ) - (partToSuperVec lam).2 k = 0 := by
    rw [← heps, ← hdelta]
    simpa [IsoRoot.pos_def] using hmem
  have hsub := partToSuperVec_delta_sub lam j k
  have heq_mul : (n : ℤ) * ((j.1 : ℤ) - (k.1 : ℤ) + 1) =
      (m : ℤ) * (((RectPartition.conjPart lam).parts k : ℤ) -
        ((RectPartition.conjPart lam).parts j : ℤ)) := by
    linarith [h0, hmem', hsub]
  have hm_dvd : (m : ℤ) ∣ (j.1 : ℤ) - (k.1 : ℤ) + 1 :=
    (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_right
      ⟨((RectPartition.conjPart lam).parts k : ℤ) -
        ((RectPartition.conjPart lam).parts j : ℤ), by linarith [heq_mul]⟩
  obtain ⟨q, hq⟩ := hm_dvd
  have hj := j.2
  have hk2 := k.2
  have hq_cases : q = 0 ∨ q = 1 := by
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
    have h1 : q * (m : ℤ) ≤ 1 * (m : ℤ) := by nlinarith
    have h2 : (-1) * (m : ℤ) < q * (m : ℤ) := by nlinarith
    have hq_le : q ≤ 1 := le_of_mul_le_mul_right h1 (by positivity)
    have hq_gt : -1 < q := lt_of_mul_lt_mul_right h2 (by positivity)
    omega
  rcases hq_cases with rfl | rfl
  · left
    have hkj : k.1 = j.1 + 1 := by omega
    have hmv : (m : ℤ) * (((RectPartition.conjPart lam).parts k : ℤ) -
        ((RectPartition.conjPart lam).parts j : ℤ)) = 0 := by rw [hq] at heq_mul; linarith
    have hdiff : ((RectPartition.conjPart lam).parts k : ℤ) -
        ((RectPartition.conjPart lam).parts j : ℤ) = 0 :=
      (mul_eq_zero.mp hmv).resolve_left (by positivity)
    exact ⟨hkj, by omega⟩
  · right
    have hjk_m : (j.1 : ℤ) + 1 = (k.1 : ℤ) + (m : ℤ) := by linarith
    have hj_m1 : j.1 = m - 1 := by omega
    have hk0 : k.1 = 0 := by omega
    have hmv : (m : ℤ) * (((RectPartition.conjPart lam).parts k : ℤ) -
        ((RectPartition.conjPart lam).parts j : ℤ)) = (m : ℤ) * (n : ℤ) := by
      rw [hq] at heq_mul; linarith
    have hdiff : ((RectPartition.conjPart lam).parts k : ℤ) -
        ((RectPartition.conjPart lam).parts j : ℤ) = (n : ℤ) :=
      mul_left_cancel₀ (by positivity) hmv
    have hc_k := (RectPartition.conjPart lam).le_cols k
    have hk_eq : k = ⟨0, hm⟩ := Fin.ext hk0
    have hj_eq : j = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := Fin.ext hj_m1
    have hck_n : (RectPartition.conjPart lam).parts ⟨0, hm⟩ = n := by rw [← hk_eq]; omega
    have hcj_0 : (RectPartition.conjPart lam).parts ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = 0 := by
      rw [← hj_eq]; omega
    have hi_n1 : i.1 = n - 1 := by
      have hcol := houter.2
      rw [hj_eq, hcj_0] at hcol
      have hi := i.2
      omega
    have hrow_full : (lam.addCorner i j).IsRowFull hn := by
      simp only [RectPartition.IsRowFull_def]
      rw [RectPartition.addCorner_parts_of_isOuterCorner houter]
      have hrev_i : i.rev = ⟨0, hn⟩ := by ext; simp [Fin.val_rev, hi_n1]; omega
      rw [hrev_i, Function.update_self, ← hrev_i, houter.1, hj_m1]
      omega
    have hcol_full : (lam.addCorner i j).IsColFull hm := by
      simp only [RectPartition.IsColFull_def]
      rw [RectPartition.conjPart_addCorner_parts houter, Function.update_of_ne]
      · exact hck_n
      · intro heq; have := congrArg Fin.val heq; simp [hj_m1] at this; omega
    exact ⟨hi_n1, hj_m1, hk0, hck_n, hcj_0, hrow_full, hcol_full⟩

/-- When $0 < n$, $0 < m$, $\gcd(n, m) = 1$, and $(i, j)$ is an outer corner of $\lambda$, any
$k \neq i$ with $\tau_{\varepsilon_i - \delta_j}(x(\lambda)) \in \Pi_{\varepsilon_k - \delta_j}$
satisfies either $k + 1 = i$ with `lam.parts i.rev = lam.parts k.rev`, or
$(i, j, k) = (0, 0, n - 1)$ (`0`-indexed) with $\lambda_0 = m$, $\lambda_{n-1} = 0$, and
$\lambda^*$ having full first row and full first column. -/
theorem svStep_col_zero_cases {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {lam : RectPartition n m}
    {i k : Fin n} {j : Fin m} (houter : lam.IsOuterCorner i j) (hk : k ≠ i)
    (hmem : svStep (IsoRoot.pos i j) (partToSuperVec lam) ∈
      svHyperplane n m (IsoRoot.pos k j)) :
    (k.1 + 1 = i.1 ∧ lam.parts i.rev = lam.parts k.rev) ∨
      (i.1 = 0 ∧ j.1 = 0 ∧ k.1 = n - 1 ∧
        lam.parts ⟨0, hn⟩ = m ∧
        lam.parts ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 ∧
        (lam.addCorner i j).IsRowFull hn ∧ (lam.addCorner i j).IsColFull hm) := by
  have h0 := partToSuperVec_mem_svHyperplane_of_outer houter
  have heps : (svStep (IsoRoot.pos i j) (partToSuperVec lam)).1 k =
      (partToSuperVec lam).1 k := by
    simp [svStep_def, svRootVec_def, IsoRoot.pos_def, hk]
  have hdelta : (svStep (IsoRoot.pos i j) (partToSuperVec lam)).2 j =
      (partToSuperVec lam).2 j + (m : ℤ) := by
    simp [svStep_def, svRootVec_def, IsoRoot.pos_def]
  simp only [svHyperplane_def, Set.mem_ofPred_eq, IsoRoot.pos_def] at h0 hmem
  simp only [superForm_root_eq, ↓reduceIte] at h0 hmem
  have hmem' : (partToSuperVec lam).1 k - ((partToSuperVec lam).2 j + (m : ℤ)) = 0 := by
    rw [← heps, ← hdelta]
    simpa [IsoRoot.pos_def] using hmem
  have hsub := partToSuperVec_eps_sub lam k i
  have heq_mul : (m : ℤ) * ((k.1 : ℤ) + 1 - (i.1 : ℤ)) =
      (n : ℤ) * ((lam.parts k.rev : ℤ) - (lam.parts i.rev : ℤ)) := by
    linarith [h0, hmem', hsub]
  have hn_dvd : (n : ℤ) ∣ (k.1 : ℤ) + 1 - (i.1 : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_right
      ⟨(lam.parts k.rev : ℤ) - (lam.parts i.rev : ℤ), by linarith [heq_mul]⟩
  obtain ⟨q, hq⟩ := hn_dvd
  have hi := i.2
  have hk2 := k.2
  have hq_cases : q = 0 ∨ q = 1 := by
    have hn1 : (1 : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hn
    have h1 : q * (n : ℤ) ≤ 1 * (n : ℤ) := by nlinarith
    have h2 : (-1) * (n : ℤ) < q * (n : ℤ) := by nlinarith
    have hq_le : q ≤ 1 := le_of_mul_le_mul_right h1 (by positivity)
    have hq_gt : -1 < q := lt_of_mul_lt_mul_right h2 (by positivity)
    omega
  rcases hq_cases with rfl | rfl
  · left
    have hki : k.1 + 1 = i.1 := by omega
    have hnv : (n : ℤ) * ((lam.parts k.rev : ℤ) - (lam.parts i.rev : ℤ)) = 0 := by
      rw [hq] at heq_mul; linarith
    have hdiff : (lam.parts k.rev : ℤ) - (lam.parts i.rev : ℤ) = 0 :=
      (mul_eq_zero.mp hnv).resolve_left (by positivity)
    exact ⟨hki, by omega⟩
  · right
    have hki_n : (k.1 : ℤ) + 1 = (i.1 : ℤ) + (n : ℤ) := by linarith
    have hi0 : i.1 = 0 := by omega
    have hk_n1 : k.1 = n - 1 := by omega
    have hnv : (n : ℤ) * ((lam.parts k.rev : ℤ) - (lam.parts i.rev : ℤ)) =
        (n : ℤ) * (m : ℤ) := by rw [hq] at heq_mul; linarith
    have hdiff : (lam.parts k.rev : ℤ) - (lam.parts i.rev : ℤ) = (m : ℤ) :=
      mul_left_cancel₀ (by positivity) hnv
    have hp_k := lam.le_cols k.rev
    have hrev_k : k.rev = ⟨0, hn⟩ := by ext; simp [Fin.val_rev, hk_n1]; omega
    have hrev_i : i.rev = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; simp [Fin.val_rev, hi0]
    have hpk_m : lam.parts ⟨0, hn⟩ = m := by rw [← hrev_k]; omega
    have hpi_0 : lam.parts ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 := by rw [← hrev_i]; omega
    have hj0 : j.1 = 0 := by
      have hrow := houter.1
      rw [hrev_i, hpi_0] at hrow
      exact hrow.symm
    have hrow_full : (lam.addCorner i j).IsRowFull hn := by
      simp only [RectPartition.IsRowFull_def]
      rw [RectPartition.addCorner_parts_of_isOuterCorner houter, Function.update_of_ne]
      · exact hpk_m
      · intro heq; have := congrArg Fin.val heq; simp [hi0] at this; omega
    have hcol_full : (lam.addCorner i j).IsColFull hm := by
      simp only [RectPartition.IsColFull_def]
      rw [RectPartition.conjPart_addCorner_parts houter]
      have hj_eq : j = ⟨0, hm⟩ := Fin.ext hj0
      rw [hj_eq, Function.update_self, ← hj_eq, houter.2, hi0]
      omega
    exact ⟨hi0, hj0, hk_n1, hpk_m, hpi_0, hrow_full, hcol_full⟩

end CoprimeConverse

section DescendingPathInverse

/-- Finset $z(\lambda) = \{\beta \in \Delta_1^+ \mid \lambda \in X_\beta\}$ of outer corners
of $\lambda$. -/
def outerCornerSet {n m : ℕ} (lam : RectPartition n m) : Finset (Fin n × Fin m) :=
  Finset.univ.filter (fun p : Fin n × Fin m ↦ lam.IsOuterCorner p.1 p.2)

/-- Finset $Y(\Lambda) = \{\alpha \in \Delta_1^+ \mid \Lambda \in \Pi_\alpha\}$ of zero entries
of $\mathbb{A}(\Lambda)$. -/
noncomputable def zeroEntrySet {n m : ℕ} (v : SuperVec ℤ n m) : Finset (Fin n × Fin m) := by
  classical
  exact Finset.univ.filter (fun p : Fin n × Fin m ↦ v ∈ svHyperplane n m (IsoRoot.pos p.1 p.2))

/-- Predicate `IsSupportedBy v mu Z` asserting that $Z \subseteq Y(v) \cap z(\mu)$, i.e., every
pair in $Z$ is both a zero entry of $\mathbb{A}(v)$ and an outer corner of $\mu$. -/
def IsSupportedBy {n m : ℕ} (v : SuperVec ℤ n m) (mu : RectPartition n m)
    (Z : Finset (Fin n × Fin m)) : Prop :=
  Z ⊆ zeroEntrySet v ∩ outerCornerSet mu

/-- Exact outer-corner recurrence for $z(\lambda^*)$ when $\lambda^* = t_\alpha(\lambda)$ is
obtained by adding an outer corner $\alpha = \varepsilon_i - \delta_j$ of $\lambda$. -/
theorem outerCornerSet_addCorner {n m : ℕ} {lam : RectPartition n m}
    {i : Fin n} {j : Fin m} (h : lam.IsOuterCorner i j) :
    (outerCornerSet lam \ {(i, j)} ⊆ outerCornerSet (lam.addCorner i j)) ∧
      (∀ (r : Fin n) (s : Fin m),
        (r, s) ∈ outerCornerSet (lam.addCorner i j) \ (outerCornerSet lam \ {(i, j)}) →
        (r = i ∧ s.1 = j.1 + 1) ∨ (r.1 + 1 = i.1 ∧ s = j)) ∧
      (∀ (hj : j.1 + 1 < m),
        (i, ⟨j.1 + 1, hj⟩) ∈ outerCornerSet (lam.addCorner i j) ↔
          (RectPartition.conjPart lam).parts ⟨j.1 + 1, hj⟩ = n - 1 - i.1) ∧
      (∀ (hi : 0 < i.1),
        (⟨i.1 - 1, by omega⟩, j) ∈ outerCornerSet (lam.addCorner i j) ↔
          lam.parts (⟨i.1 - 1, by omega⟩ : Fin n).rev = j.1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨r, s⟩ hrs
    simp only [Finset.mem_sdiff, outerCornerSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Prod.mk.injEq, not_and] at hrs ⊢
    obtain ⟨houter_rs, hne⟩ := hrs
    have hr_ne : r ≠ i := by
      intro hri
      apply hne hri
      subst hri
      ext
      have := h.1
      have := houter_rs.1
      omega
    have hs_ne : s ≠ j := by
      intro hsj
      apply hne _ hsj
      subst hsj
      ext
      have := h.2
      have := houter_rs.2
      have hi := i.2
      have hr := r.2
      omega
    refine ⟨?_, ?_⟩
    · rw [RectPartition.addCorner_parts_of_isOuterCorner h, Function.update_of_ne]
      · exact houter_rs.1
      · exact fun heq ↦ hr_ne (Fin.rev_inj.mp heq)
    · rw [RectPartition.conjPart_addCorner_parts h, Function.update_of_ne hs_ne]
      exact houter_rs.2
  · intro r s hrs
    simp only [Finset.mem_sdiff, outerCornerSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Prod.mk.injEq, not_and] at hrs
    obtain ⟨houter', hnot⟩ := hrs
    by_cases hri : r = i
    · left
      subst hri
      refine ⟨rfl, ?_⟩
      have hrow' := houter'.1
      rw [RectPartition.addCorner_parts_of_isOuterCorner h, Function.update_self, h.1] at hrow'
      omega
    · by_cases hsj : s = j
      · right
        subst hsj
        refine ⟨?_, rfl⟩
        have hcol' := houter'.2
        rw [RectPartition.conjPart_addCorner_parts h, Function.update_self, h.2] at hcol'
        have hi := i.2
        have hr := r.2
        omega
      · exfalso
        exact hnot ⟨by
          have hrow' := houter'.1
          rw [RectPartition.addCorner_parts_of_isOuterCorner h,
            Function.update_of_ne (fun heq ↦ hri (Fin.rev_inj.mp heq))] at hrow'
          exact hrow', by
          have hcol' := houter'.2
          rw [RectPartition.conjPart_addCorner_parts h, Function.update_of_ne hsj] at hcol'
          exact hcol'⟩ (fun _ ↦ hsj)
  · intro hj
    dsimp only [outerCornerSet]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, RectPartition.IsOuterCorner_def]
    rw [RectPartition.addCorner_parts_of_isOuterCorner h, Function.update_self, h.1,
      RectPartition.conjPart_addCorner_parts h, Function.update_of_ne]
    · simp
    · intro heq; have := congrArg Fin.val heq; simp at this
  · intro hi
    dsimp only [outerCornerSet]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, RectPartition.IsOuterCorner_def]
    have hrev_ne : (⟨i.1 - 1, by omega⟩ : Fin n).rev ≠ i.rev := by
      intro heq
      have := congrArg Fin.val (Fin.rev_inj.mp heq)
      simp at this
      omega
    rw [RectPartition.addCorner_parts_of_isOuterCorner h, Function.update_of_ne hrev_ne,
      RectPartition.conjPart_addCorner_parts h, Function.update_self, h.2]
    have hi2 := i.2
    simp only [and_iff_left_iff_imp]
    intro _
    omega

theorem outerCornerSet_nonempty_of_ne_full {n m : ℕ} (hn : 0 < n)
    {lam : RectPartition n m} (hne : lam ≠ RectPartition.full n m) :
    (outerCornerSet lam).Nonempty := by
  have hex : ∃ q : Fin n, lam.parts q < m := by
    by_contra h0
    push Not at h0
    apply hne
    ext q
    have hle := lam.le_cols q
    have hge := h0 q
    simp only [RectPartition.full_def]
    omega
  let S := Finset.univ.filter (fun q : Fin n ↦ lam.parts q < m)
  have hS : S.Nonempty := by
    rcases hex with ⟨q, hq⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  let q₀ := S.min' hS
  have hq₀_mem : q₀ ∈ S := Finset.min'_mem S hS
  have hq₀_lt : lam.parts q₀ < m := (Finset.mem_filter.mp hq₀_mem).2
  let r : Fin n := q₀.rev
  let s : Fin m := ⟨lam.parts q₀, hq₀_lt⟩
  refine ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  refine ⟨by simp only [r, s, Fin.rev_rev], ?_⟩
  have hle : (RectPartition.conjPart lam).parts s ≤ q₀.1 := by
    by_contra hgt
    push Not at hgt
    have hlt := (RectPartition.lt_parts_iff_lt_conjPart lam q₀ s).mpr hgt
    dsimp only [s] at hlt
    omega
  have hge : q₀.1 ≤ (RectPartition.conjPart lam).parts s := by
    by_cases hq0 : q₀.1 = 0
    · omega
    · let q_prev : Fin n := ⟨q₀.1 - 1, by omega⟩
      have hnot_mem : q_prev ∉ S := by
        intro hmem
        have hle_min := Finset.min'_le S q_prev hmem
        change q₀.1 ≤ q_prev.1 at hle_min
        dsimp only [q_prev] at hle_min
        omega
      have heq_prev : lam.parts q_prev = m := by
        have hle_p := lam.le_cols q_prev
        have hnot_lt : ¬ lam.parts q_prev < m :=
          fun hlt ↦ hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        omega
      have hlt_prev : s.1 < lam.parts q_prev := by
        dsimp only [s]; rw [heq_prev]; exact hq₀_lt
      have hlt_conj := (RectPartition.lt_parts_iff_lt_conjPart lam q_prev s).mp hlt_prev
      dsimp only [q_prev] at hlt_conj
      omega
  have hrev_r : n - 1 - r.1 = q₀.1 := by
    simp only [r, Fin.val_rev]
    have := q₀.2
    omega
  exact hrev_r ▸ le_antisymm hle hge

theorem parts_le_of_outerCornerSet_subset {n m : ℕ} (hn : 0 < n)
    {mu lam : RectPartition n m}
    (hsub : outerCornerSet lam ⊆ outerCornerSet mu) :
    ∀ q : Fin n, mu.parts q ≤ lam.parts q := by
  intro q
  by_cases hfull : lam.parts q = m
  · rw [hfull]; exact mu.le_cols q
  · have hlt_m : lam.parts q < m := lt_of_le_of_ne (lam.le_cols q) hfull
    let S := Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ q.1 ∧ lam.parts k = lam.parts q)
    have hS : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _, rfl⟩⟩
    let k₀ := S.min' hS
    have hk₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
    have hk₀_le : k₀.1 ≤ q.1 := hk₀_mem.2.1
    change k₀.1 ≤ q.1 at hk₀_le
    have hk₀_eq : lam.parts k₀ = lam.parts q := hk₀_mem.2.2
    let r : Fin n := k₀.rev
    let s : Fin m := ⟨lam.parts k₀, by omega⟩
    have houter_lam : lam.IsOuterCorner r s := by
      refine ⟨by simp only [r, s, Fin.rev_rev], ?_⟩
      have hle : (RectPartition.conjPart lam).parts s ≤ k₀.1 := by
        by_contra hgt
        push Not at hgt
        have hlt := (RectPartition.lt_parts_iff_lt_conjPart lam k₀ s).mpr hgt
        dsimp only [s] at hlt
        omega
      have hge : k₀.1 ≤ (RectPartition.conjPart lam).parts s := by
        by_cases hk0 : k₀.1 = 0
        · omega
        · let k_prev : Fin n := ⟨k₀.1 - 1, by omega⟩
          have hnot_mem : k_prev ∉ S := by
            intro hmem
            have hle_min := Finset.min'_le S k_prev hmem
            change k₀.1 ≤ k_prev.1 at hle_min
            dsimp only [k_prev] at hle_min
            omega
          have hgt_prev : lam.parts k₀ < lam.parts k_prev := by
            have hanti := lam.antitone (by simp only [Fin.le_def, k_prev]; omega : k_prev ≤ k₀)
            have hkprev_le : k_prev.1 ≤ q.1 :=
              Nat.le_trans (Nat.sub_le _ _) hk₀_le
            have hne_prev : lam.parts k_prev ≠ lam.parts q :=
              fun heq ↦ hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkprev_le, heq⟩)
            omega
          have hlt_prev : s.1 < lam.parts k_prev := by dsimp only [s]; exact hgt_prev
          have hlt_conj := (RectPartition.lt_parts_iff_lt_conjPart lam k_prev s).mp hlt_prev
          dsimp only [k_prev] at hlt_conj
          omega
      have hrev_r : n - 1 - r.1 = k₀.1 := by
        simp only [r, Fin.val_rev]
        have := k₀.2
        omega
      exact hrev_r ▸ le_antisymm hle hge
    have hmem_mu := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ (r, s), houter_lam⟩)
    have houter_mu : mu.IsOuterCorner r s := (Finset.mem_filter.mp hmem_mu).2
    have hmu_k₀ : mu.parts k₀ = lam.parts k₀ := by
      have h1 := houter_mu.1
      simp only [r, s, Fin.rev_rev] at h1
      exact h1
    have hanti_mu := mu.antitone (by simp only [Fin.le_def]; exact hk₀_le : k₀ ≤ q)
    omega

noncomputable instance instFintypeRectPartition (n m : ℕ) : Fintype (RectPartition n m) :=
  Fintype.ofInjective
    (fun lam : RectPartition n m ↦ fun k : Fin n ↦
      (⟨lam.parts k, Nat.lt_succ_of_le (lam.le_cols k)⟩ : Fin (m + 1)))
    (fun a b h ↦ by
      ext k
      exact congrArg Fin.val (congrFun h k))

/-- Lexicographic score `|Y(Λ) ∩ z(μ)| * (n * m + 1) + |μ|` maximizing first the number of zero
entries of $\mathbb{A}(\Lambda)$ supported by outer corners of $\mu$, and second the box count
$|\mu|$. -/
noncomputable def pathSupportScore {n m : ℕ} (v : SuperVec ℤ n m) (mu : RectPartition n m) : ℕ :=
  (zeroEntrySet v ∩ outerCornerSet mu).card * (n * m + 1) + mu.card

/-- Partition $a(\Lambda) \in X$ maximizing `pathSupportScore Λ` over all partitions in the
$n \times m$ rectangle. -/
noncomputable def leftInvPart {n m : ℕ} (v : SuperVec ℤ n m) : RectPartition n m :=
  Classical.choose
    (Finset.exists_max_image Finset.univ (pathSupportScore v)
      ⟨RectPartition.empty n m, Finset.mem_univ _⟩)

/-- Zero-support set $Z(\Lambda) = Y(\Lambda) \cap z(a(\Lambda))$ of outer corners of
$a(\Lambda)$ lying in $Y(\Lambda)$. -/
noncomputable def zeroSupportSet {n m : ℕ} (v : SuperVec ℤ n m) : Finset (Fin n × Fin m) :=
  zeroEntrySet v ∩ outerCornerSet (leftInvPart v)

theorem leftInvPart_spec {n m : ℕ} (v : SuperVec ℤ n m) (mu : RectPartition n m) :
    pathSupportScore v mu ≤ pathSupportScore v (leftInvPart v) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (pathSupportScore v)
      ⟨RectPartition.empty n m, Finset.mem_univ _⟩)).2 mu (Finset.mem_univ mu)

theorem card_le_mul (n m : ℕ) (mu : RectPartition n m) : mu.card ≤ n * m := by
  calc
    mu.card = ∑ k ∈ Finset.univ, mu.parts k := rfl
    _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin n)), m := Finset.sum_le_sum (fun k _ ↦ mu.le_cols k)
    _ = n * m := by simp

/-- Left-inverse property of $a$: for $0 < n$, $0 < m$, $\gcd(n, m) = 1$, and every proper
subpartition $\lambda \neq \mathbf{R}$, one has $a(x(\lambda)) = \lambda$. -/
theorem leftInvPart_partToSuperVec {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {lam : RectPartition n m} (hne : lam ≠ RectPartition.full n m) :
    leftInvPart (partToSuperVec lam) = lam := by
  let v := partToSuperVec lam
  let mu := leftInvPart v
  have hscore_max : pathSupportScore v lam ≤ pathSupportScore v mu := leftInvPart_spec v lam
  have hsub_lam : outerCornerSet lam ⊆ zeroEntrySet v := by
    intro ⟨r, s⟩ hrs
    simp only [outerCornerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hrs
    simp only [zeroEntrySet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact partToSuperVec_mem_svHyperplane_of_outer hrs
  have hinter_lam : zeroEntrySet v ∩ outerCornerSet lam = outerCornerSet lam :=
    Finset.inter_eq_right.mpr hsub_lam
  have hne_corners : (outerCornerSet lam).Nonempty := outerCornerSet_nonempty_of_ne_full hn hne
  have hcard_pos : 1 ≤ (outerCornerSet lam).card := Finset.card_pos.mpr hne_corners
  by_cases hcorner0 : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ⟨0, hm⟩) ∈ outerCornerSet mu
  · have hmu_empty : mu = RectPartition.empty n m := by
      have houter0 : mu.IsOuterCorner ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨0, hm⟩ :=
        (Finset.mem_filter.mp hcorner0).2
      have hrev : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).rev = ⟨0, hn⟩ := by
        ext; simp [Fin.val_rev]; omega
      have h0 : mu.parts ⟨0, hn⟩ = 0 := by
        have := houter0.1; rw [hrev] at this; exact this
      ext q
      have hanti := mu.antitone (show (⟨0, hn⟩ : Fin n) ≤ q from Nat.zero_le q.1)
      simp only [RectPartition.empty_def]
      omega
    have hmu_card0 : mu.card = 0 := by
      rw [hmu_empty]; simp only [RectPartition.empty_def, RectPartition.card_def]; simp
    have hmu_corners : outerCornerSet mu = {(⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ⟨0, hm⟩)} := by
      ext ⟨r, s⟩
      simp only [outerCornerSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro houter
        rw [hmu_empty] at houter
        have hs0 : s.1 = 0 := by have := houter.1; simp [RectPartition.empty_def] at this; omega
        have hr_n1 : r.1 = n - 1 := by
          have hcol := houter.2
          have hc0 : (RectPartition.conjPart (RectPartition.empty n m)).parts s = 0 := by
            simp only [RectPartition.conjPart_def, RectPartition.empty_def]
            simp
          rw [hc0] at hcol
          have hr := r.2
          omega
        exact ⟨Fin.ext hr_n1, Fin.ext hs0⟩
      · rintro ⟨rfl, rfl⟩
        rw [hmu_empty]
        refine ⟨by simp [RectPartition.empty_def], ?_⟩
        simp only [RectPartition.conjPart_def, RectPartition.empty_def]
        simp
    have hmu_supp_le1 : (zeroEntrySet v ∩ outerCornerSet mu).card ≤ 1 := by
      calc
        (zeroEntrySet v ∩ outerCornerSet mu).card ≤ (outerCornerSet mu).card :=
          Finset.card_le_card Finset.inter_subset_right
        _ = 1 := by rw [hmu_corners, Finset.card_singleton]
    by_cases hlam0 : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ⟨0, hm⟩) ∈ outerCornerSet lam
    · have hlam_empty : lam = RectPartition.empty n m := by
        have houter0 : lam.IsOuterCorner ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨0, hm⟩ :=
          (Finset.mem_filter.mp hlam0).2
        have hrev : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).rev = ⟨0, hn⟩ := by
          ext; simp [Fin.val_rev]; omega
        have h0 : lam.parts ⟨0, hn⟩ = 0 := by
          have := houter0.1; rw [hrev] at this; exact this
        ext q
        have hanti := lam.antitone (show (⟨0, hn⟩ : Fin n) ≤ q from Nat.zero_le q.1)
        simp only [RectPartition.empty_def]
        omega
      exact hmu_empty.trans hlam_empty.symm
    · exfalso
      have hlam_pos : 1 ≤ lam.card := by
        have hpos0 : 1 ≤ lam.parts ⟨0, hn⟩ := by
          by_contra h0
          have hp0 : lam.parts ⟨0, hn⟩ = 0 := by omega
          apply hlam0
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · have hrev : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).rev = ⟨0, hn⟩ := by
              ext; simp [Fin.val_rev]; omega
            rw [hrev, hp0]
          · simp only [RectPartition.conjPart_def]
            have hempty : Finset.univ.filter (fun i : Fin n ↦ 0 < lam.parts i) = ∅ := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_lt]
              have hanti := lam.antitone (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le i.1)
              omega
            rw [hempty, Finset.card_empty]
            simp
        calc
          1 ≤ lam.parts ⟨0, hn⟩ := hpos0
          _ ≤ lam.card :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      dsimp only [pathSupportScore] at hscore_max
      rw [hinter_lam, hmu_card0] at hscore_max
      nlinarith [card_le_mul n m lam]
  · have hsub_inter : zeroEntrySet v ∩ outerCornerSet mu ⊆ outerCornerSet lam := by
      intro ⟨r, s⟩ hrs
      simp only [Finset.mem_inter, zeroEntrySet, outerCornerSet, Finset.mem_filter,
        Finset.mem_univ, true_and] at hrs ⊢
      rcases (partToSuperVec_mem_svHyperplane_pos_iff hn hm hcop lam r s).mp hrs.1 with
        houter_lam | ⟨hr_n1, hs_0, _, _⟩
      · exact houter_lam
      · exfalso
        apply hcorner0
        have hr_eq : r = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext hr_n1
        have hs_eq : s = ⟨0, hm⟩ := Fin.ext hs_0
        rw [hr_eq, hs_eq] at hrs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs.2⟩
    have hcard_inter_le :
        (zeroEntrySet v ∩ outerCornerSet mu).card ≤ (outerCornerSet lam).card :=
      Finset.card_le_card hsub_inter
    have hcard_inter_eq :
        (zeroEntrySet v ∩ outerCornerSet mu).card = (outerCornerSet lam).card := by
      dsimp only [pathSupportScore] at hscore_max
      rw [hinter_lam] at hscore_max
      have hle_mu := card_le_mul n m mu
      nlinarith
    have hinter_eq : zeroEntrySet v ∩ outerCornerSet mu = outerCornerSet lam :=
      Finset.eq_of_subset_of_card_le hsub_inter (by omega)
    have hsub_mu : outerCornerSet lam ⊆ outerCornerSet mu := by
      rw [← hinter_eq]
      exact Finset.inter_subset_right
    have hparts_le := parts_le_of_outerCornerSet_subset hn hsub_mu
    have hmu_card_le : mu.card ≤ lam.card := Finset.sum_le_sum (fun q _ ↦ hparts_le q)
    have hmu_card_eq : mu.card = lam.card := by
      dsimp only [pathSupportScore] at hscore_max
      rw [hinter_lam, hcard_inter_eq] at hscore_max
      omega
    ext q
    by_contra hne_q
    have hlt_q : mu.parts q < lam.parts q := Nat.lt_of_le_of_ne (hparts_le q) hne_q
    have hstrict : ∑ r ∈ Finset.univ, mu.parts r < ∑ r ∈ Finset.univ, lam.parts r :=
      Finset.sum_lt_sum (fun r _ ↦ hparts_le r) ⟨q, Finset.mem_univ q, hlt_q⟩
    change mu.card < lam.card at hstrict
    omega

theorem zeroSupportSet_partToSuperVec {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {lam : RectPartition n m} (hne : lam ≠ RectPartition.full n m) :
    zeroSupportSet (partToSuperVec lam) = outerCornerSet lam := by
  dsimp only [zeroSupportSet]
  rw [leftInvPart_partToSuperVec hn hm hcop hne]
  refine Finset.inter_eq_right.mpr ?_
  intro ⟨r, s⟩ hrs
  simp only [outerCornerSet, zeroEntrySet, Finset.mem_filter, Finset.mem_univ, true_and] at hrs ⊢
  exact partToSuperVec_mem_svHyperplane_of_outer hrs

/-- Zero-support recurrence for $Z(\tau_\alpha(x(\lambda)))$ when $0 < n$, $0 < m$,
$\gcd(n, m) = 1$, $\alpha = \varepsilon_i - \delta_j$ is an outer corner of $\lambda$, and
$\lambda^* = t_\alpha(\lambda) \neq \mathbf{R}$. -/
theorem zeroSupportSet_svStep {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {lam : RectPartition n m}
    {i : Fin n} {j : Fin m} (h : lam.IsOuterCorner i j)
    (hne : lam.addCorner i j ≠ RectPartition.full n m) :
    let Z := zeroSupportSet (partToSuperVec lam)
    let Z' := zeroSupportSet (svStep (IsoRoot.pos i j) (partToSuperVec lam))
    (Z \ {(i, j)} ⊆ Z') ∧
      (∀ (r : Fin n) (s : Fin m), (r, s) ∈ Z' \ (Z \ {(i, j)}) →
        (r = i ∧ s.1 = j.1 + 1) ∨ (r.1 + 1 = i.1 ∧ s = j)) ∧
      (∀ (hj : j.1 + 1 < m),
        (i, ⟨j.1 + 1, hj⟩) ∈ Z' ↔
          (RectPartition.conjPart lam).parts ⟨j.1 + 1, hj⟩ = n - 1 - i.1) ∧
      (∀ (hi : 0 < i.1),
        (⟨i.1 - 1, by omega⟩, j) ∈ Z' ↔
          lam.parts (⟨i.1 - 1, by omega⟩ : Fin n).rev = j.1) := by
  have hlam_ne : lam ≠ RectPartition.full n m := by
    intro hfull
    rw [hfull] at h
    have hrow := h.1
    simp only [RectPartition.full_def] at hrow
    have hj := j.2
    omega
  have hstep : svStep (IsoRoot.pos i j) (partToSuperVec lam) =
      partToSuperVec (lam.addCorner i j) := by
    have hdom : lam ∈ cornerDomain (IsoRoot.pos i j) := by
      simpa [cornerDomain_def, IsoRoot.pos_def] using h
    have h1 := partToSuperVec_cornerStep (r := IsoRoot.pos i j) hdom
    simp only [cornerStep_def, IsoRoot.pos_def, ↓reduceIte] at h1
    simpa [IsoRoot.pos_def] using h1.symm
  dsimp only
  rw [hstep, zeroSupportSet_partToSuperVec hn hm hcop hlam_ne,
    zeroSupportSet_partToSuperVec hn hm hcop hne]
  exact outerCornerSet_addCorner h

/-- Equivariance of the left inverse $a$ under outer-corner addition: for $0 < n$, $0 < m$,
$\gcd(n, m) = 1$, an outer corner $\alpha = \varepsilon_i - \delta_j$ of $\lambda$, and
$\lambda^* = t_\alpha(\lambda) \neq \mathbf{R}$, one has
$a(\tau_\alpha(x(\lambda))) = \lambda^*$. -/
theorem leftInvPart_svStep {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {lam : RectPartition n m}
    {i : Fin n} {j : Fin m} (h : lam.IsOuterCorner i j)
    (hne : lam.addCorner i j ≠ RectPartition.full n m) :
    leftInvPart (svStep (IsoRoot.pos i j) (partToSuperVec lam)) = lam.addCorner i j := by
  have hstep : svStep (IsoRoot.pos i j) (partToSuperVec lam) =
      partToSuperVec (lam.addCorner i j) := by
    have hdom : lam ∈ cornerDomain (IsoRoot.pos i j) := by
      simpa [cornerDomain_def, IsoRoot.pos_def] using h
    have h1 := partToSuperVec_cornerStep (r := IsoRoot.pos i j) hdom
    simp only [cornerStep_def, IsoRoot.pos_def, ↓reduceIte] at h1
    simpa [IsoRoot.pos_def] using h1.symm
  rw [hstep]
  exact leftInvPart_partToSuperVec hn hm hcop hne

end DescendingPathInverse

section RotationIdentities

/-- When $0 < n$ and $\lambda$ has a full first row (`IsRowFull`), row deletion satisfies
$x(\lambda^{-_\mathtt{r}}) + \mathbf{m} = \nu(x(\lambda))$. -/
theorem partToSuperVec_rowDel {n m : ℕ} (hn : 0 < n) (lam : RectPartition n m)
    (hfull : lam.IsRowFull hn) :
    partToSuperVec lam.rowDel + constSuperVec (m : ℤ) =
      nuVecPerm hn (partToSuperVec lam) := by
  ext k
  · simp only [Prod.fst_add, Pi.add_apply, partToSuperVec_def, constSuperVec_def, nuVecPerm_def,
      RectPartition.rowDel_parts]
    have hk := k.2
    have hrev_k : k.rev.1 = n - (k.1 + 1) := Fin.val_rev k
    by_cases hk0 : k.1 = 0
    · have hnot_lt : ¬ k.rev.1 + 1 < n := by omega
      simp only [hnot_lt, ↓reduceDIte]
      have hidx : nuIdx hn k = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
        simp only [nuIdx_def]
        ext; simp [hk0]
      rw [hidx]
      have hrev_last : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).rev = ⟨0, hn⟩ := by
        ext; simp [Fin.val_rev]; omega
      rw [hrev_last, hfull, hk0]
      have hn1 : 1 ≤ n := hn
      push_cast [hn1]
      ring
    · have hlt : k.rev.1 + 1 < n := by omega
      simp only [hlt, ↓reduceDIte]
      have hidx : nuIdx hn k = ⟨k.1 - 1, by omega⟩ := by
        simp only [nuIdx_def]
        have hmod : (k.1 + n - 1) % n = k.1 - 1 := by
          have heq : k.1 + n - 1 = (k.1 - 1) + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact Fin.ext hmod
      rw [hidx]
      have hrev_eq : (⟨k.1 - 1, by omega⟩ : Fin n).rev = ⟨k.rev.1 + 1, hlt⟩ := by
        ext; simp [Fin.val_rev]; omega
      rw [hrev_eq]
      have hsub : ((k.1 - 1 : ℕ) : ℤ) = (k.1 : ℤ) - 1 := Nat.cast_sub (by omega)
      rw [hsub]
      ring
  · simp only [Prod.snd_add, Pi.add_apply, partToSuperVec_def, constSuperVec_def, nuVecPerm_def]
    rw [RectPartition.conjPart_rowDel_parts hn hfull k]
    have hpos : 1 ≤ (RectPartition.conjPart lam).parts k := by
      apply (RectPartition.lt_parts_iff_lt_conjPart lam ⟨0, hn⟩ k).mp
      rw [hfull]
      exact k.2
    have hsub : (((RectPartition.conjPart lam).parts k - 1 : ℕ) : ℤ) =
        ((RectPartition.conjPart lam).parts k : ℤ) - 1 := Nat.cast_sub hpos
    rw [hsub]
    ring

/-- When $0 < m$ and $\lambda$ has a full first column (`IsColFull`), column deletion satisfies
$x(\lambda^{-_\mathtt{c}}) + \mathbf{n} = \eta(x(\lambda))$. -/
theorem partToSuperVec_colDel {n m : ℕ} (hm : 0 < m) (lam : RectPartition n m)
    (hfull : lam.IsColFull hm) :
    partToSuperVec lam.colDel + constSuperVec (n : ℤ) =
      etaVecPerm hm (partToSuperVec lam) := by
  ext k
  · simp only [Prod.fst_add, Pi.add_apply, partToSuperVec_def, constSuperVec_def, etaVecPerm_def,
      RectPartition.colDel_parts]
    have hpos : 1 ≤ lam.parts k.rev := by
      have hlt := (RectPartition.lt_parts_iff_lt_conjPart lam k.rev ⟨0, hm⟩).mpr
      apply hlt
      rw [hfull]
      exact k.rev.2
    have hsub : ((lam.parts k.rev - 1 : ℕ) : ℤ) = (lam.parts k.rev : ℤ) - 1 := Nat.cast_sub hpos
    rw [hsub]
    ring
  · simp only [Prod.snd_add, Pi.add_apply, partToSuperVec_def, constSuperVec_def, etaVecPerm_def]
    rw [RectPartition.conjPart_colDel_parts hm k]
    have hk := k.2
    by_cases hlast : k.1 + 1 < m
    · simp only [hlast, ↓reduceDIte]
      have hidx : etaIdx hm k = ⟨k.1 + 1, hlast⟩ := by
        simp only [etaIdx_def]
        exact Fin.ext (Nat.mod_eq_of_lt hlast)
      rw [hidx]
      push_cast
      ring
    · simp only [hlast, ↓reduceDIte]
      have hidx : etaIdx hm k = ⟨0, hm⟩ := by
        simp only [etaIdx_def]
        have heq : k.1 + 1 = m := by omega
        ext; simp [heq]
      rw [hidx, hfull]
      have hk_eq : (k.1 : ℤ) = (m : ℤ) - 1 := by omega
      rw [hk_eq]
      ring

end RotationIdentities

section DefinitionalApi

theorem outerCornerSet_def {n m : ℕ} (lam : RectPartition n m) :
    outerCornerSet lam =
      Finset.univ.filter (fun p : Fin n × Fin m ↦ lam.IsOuterCorner p.1 p.2) := rfl

theorem zeroEntrySet_def {n m : ℕ} (v : SuperVec ℤ n m) :
    zeroEntrySet v =
      @Finset.filter (Fin n × Fin m)
        (fun p : Fin n × Fin m ↦ v ∈ svHyperplane n m (IsoRoot.pos p.1 p.2))
        (Classical.decPred _) Finset.univ := rfl

theorem pathSupportScore_def {n m : ℕ} (v : SuperVec ℤ n m) (mu : RectPartition n m) :
    pathSupportScore v mu =
      (zeroEntrySet v ∩ outerCornerSet mu).card * (n * m + 1) + mu.card := rfl

theorem leftInvPart_def {n m : ℕ} (v : SuperVec ℤ n m) :
    leftInvPart v =
      Classical.choose
        (Finset.exists_max_image Finset.univ (pathSupportScore v)
          ⟨RectPartition.empty n m, Finset.mem_univ _⟩) := rfl

theorem zeroSupportSet_def {n m : ℕ} (v : SuperVec ℤ n m) :
    zeroSupportSet v = zeroEntrySet v ∩ outerCornerSet (leftInvPart v) := rfl

end DefinitionalApi

end Papers.arxiv_2412_16259
