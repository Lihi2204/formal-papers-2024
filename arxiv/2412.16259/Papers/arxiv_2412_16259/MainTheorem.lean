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

public import Papers.arxiv_2412_16259.CoprimeInverse

/-!
# The Equivariant Bijection $\hat{x} : [X \times \mathbb{Z}] \to \mathbf{O}$ (Main Theorem)

This module formalizes Subsection 3.6 (`\label{eof}`) and Main Theorem `\ref{iir}` of
Ian M. Musson, *Young diagrams, deformed Calogero-Moser systems and Cayley graphs*
(`arXiv:2412.16259v1`):

1. **The map $\hat{x} : [X \times \mathbb{Z}] \to \mathbb{Z}^{n|m}$** (Subsection 3.6):
   construction of $x(\lambda, in + jm) = \eta^{-i}\nu^{-j}x(\lambda) + i\mathbf{n} + j\mathbf{m}$
   (`\eqref{xdef}`), well-definedness on equivalence classes `quotToSuperVec` ($\hat{x}$),
   hyperplane equivalence (Lemma `\ref{rex}`), and step equivariance (Lemma `\ref{rjg}`,
   `\eqref{gjt}`).
2. **Fiber uniqueness and injectivity** (Subsection 3.6):
   classification of singleton zero-entry sets $Y(\Lambda)$ (Lemma `\ref{dbc}`), fiber
   uniqueness at $\Lambda_0 + kmn\mathbf{1}$ (Lemma `\ref{zbc}`), inductive injectivity step
   (Lemma `\ref{rqg}`), bijectivity $\hat{x} : [X \times \mathbb{Z}] \simeq \mathbf{O}$ (Theorem
   `\ref{rjt}`), and Main Theorem `\ref{iir}` (`IsEquivariantBijection` and Cayley digraph
   isomorphism).

## Main declarations

- `Papers.arxiv_2412_16259.quotToSuperVec`: $\hat{x} : [X \times \mathbb{Z}] \to \mathbb{Z}^{n|m}$
  (`\eqref{xdef}`).
- `Papers.arxiv_2412_16259.quotToSuperVec_mem_equivClassDomain_iff` (Lemma `\ref{rex}`).
- `Papers.arxiv_2412_16259.quotToSuperVec_equivClassStep` (Lemma `\ref{rjg}`).
- `Papers.arxiv_2412_16259.zeroEntrySet_singleton_iff` (Lemma `\ref{dbc}`),
  `Papers.arxiv_2412_16259.quotToSuperVec_unique_of_baseLambda0_shift` (Lemma `\ref{zbc}`),
  `Papers.arxiv_2412_16259.quotToSuperVec_injective_step` (Lemma `\ref{rqg}`).
- `Papers.arxiv_2412_16259.quotToSuperVec_injective`,
  `Papers.arxiv_2412_16259.quotToSuperVec_range_eq_svOrbit` (Theorem `\ref{rjt}`).
- `Papers.arxiv_2412_16259.hatXEquiv`,
  `Papers.arxiv_2412_16259.hatXEquiv_empty_zero`,
  `Papers.arxiv_2412_16259.mainTheorem_equivariantBijection`,
  `Papers.arxiv_2412_16259.mainTheorem_cayleyDigraphIso`,
  `Papers.arxiv_2412_16259.isTransitiveAction_equivClassAction`,
  `Papers.arxiv_2412_16259.isTransitiveAction_svOrbit` (Main Theorem `\ref{iir}`).

## Source correspondence

- `main.tex` (`arXiv:2412.16259v1`, Subsection 3.6 `\label{eof}`,
  Main Theorem `\ref{iir}`, Lemmas `\ref{rex}`, `\ref{rjg}`, `\ref{dbc}`, `\ref{zbc}`,
  `\ref{rqg}`, Theorem `\ref{rjt}`).
-/

@[expose] public section

namespace Papers.arxiv_2412_16259

open CategoryTheory LieSuperalgebra

section MapXHat

theorem etaVecPerm_pow_mul_m {n m : ℕ} (hm : 0 < m) (q : ℤ) (v : SuperVec ℤ n m) :
    (etaVecPerm (n := n) hm ^ (q * m)) v = v := by
  rw [mul_comm, zpow_mul]
  have hm_pow : (etaVecPerm (n := n) hm ^ (m : ℤ)) = 1 := by
    rw [zpow_natCast]
    ext u
    · suffices hfst : ∀ (k : ℕ) (i : Fin n), ((etaVecPerm (n := n) hm ^ k) u).1 i = u.1 i from
        hfst m _
      intro k
      induction k with
      | zero => intro i; rfl
      | succ k ih =>
        intro i
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih i
    · suffices hpow : ∀ (k : ℕ) (j : Fin m),
          ((etaVecPerm (n := n) hm ^ k) u).2 j = u.2 ⟨(j.1 + k) % m, Nat.mod_lt _ hm⟩ by
        rename_i idx
        have h0 := hpow m idx
        refine h0.trans (congrArg u.2 (Fin.ext ?_))
        simp [Nat.add_mod_right, Nat.mod_eq_of_lt idx.2]
      intro k
      induction k with
      | zero =>
        intro j
        exact congrArg u.2 (Fin.ext (Nat.mod_eq_of_lt j.2).symm)
      | succ k ih =>
        intro j
        rw [pow_succ', Equiv.Perm.mul_apply]
        change ((etaVecPerm (n := n) hm ^ k) u).2 (etaIdx hm j) = _
        rw [ih]
        refine congrArg u.2 (Fin.ext ?_)
        simp only [etaIdx_def]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1
        ring
  rw [hm_pow, one_zpow]
  rfl

theorem nuVecPerm_pow_mul_n {n m : ℕ} (hn : 0 < n) (q : ℤ) (v : SuperVec ℤ n m) :
    (nuVecPerm (m := m) hn ^ (q * n)) v = v := by
  rw [mul_comm, zpow_mul]
  have hn_pow : (nuVecPerm (m := m) hn ^ (n : ℤ)) = 1 := by
    rw [zpow_natCast]
    ext u
    · suffices hpow : ∀ (k : ℕ) (i : Fin n),
          ((nuVecPerm (m := m) hn ^ k) u).1 i =
            u.1 ⟨(i.1 + k * (n - 1)) % n, Nat.mod_lt _ hn⟩ by
        rename_i idx
        have h0 := hpow n idx
        have hmod : (idx.1 + n * (n - 1)) % n = idx.1 := by
          rw [show idx.1 + n * (n - 1) = idx.1 + (n - 1) * n by ring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt idx.2]
        exact h0.trans (congrArg u.1 (Fin.ext hmod))
      intro k
      induction k with
      | zero =>
        intro i
        exact congrArg u.1 (Fin.ext (by simp [Nat.mod_eq_of_lt i.2]))
      | succ k ih =>
        intro i
        rw [pow_succ', Equiv.Perm.mul_apply]
        change ((nuVecPerm (m := m) hn ^ k) u).1 (nuIdx hn i) = _
        rw [ih]
        refine congrArg u.1 (Fin.ext ?_)
        simp only [nuIdx_def]
        have hsub : (i.1 + (k + 1) * (n - 1)) = (i.1 + k * (n - 1)) + (n - 1) := by ring
        rw [hsub, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1
        omega
    · suffices hsnd : ∀ (k : ℕ) (j : Fin m), ((nuVecPerm (m := m) hn ^ k) u).2 j = u.2 j from
        hsnd n _
      intro k
      induction k with
      | zero => intro j; rfl
      | succ k ih =>
        intro j
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih j
  rw [hn_pow, one_zpow]
  rfl

theorem etaVecPerm_comm_nuVecPerm {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Commute (etaVecPerm (n := n) hm) (nuVecPerm (m := m) hn) := by
  ext v idx <;> rfl

theorem rotVec_add_const {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (i j : ℤ) (v : SuperVec ℤ n m) (c : ℤ) :
    rotVec hn hm i j (v + constSuperVec c) = rotVec hn hm i j v + constSuperVec c := by
  have hnu_pos : ∀ (u : SuperVec ℤ n m), (nuVecPerm (m := m) hn) (u + constSuperVec c) =
      (nuVecPerm (m := m) hn) u + constSuperVec c := by
    intro u; ext idx <;> simp [nuVecPerm_def, constSuperVec_def]
  have hnu : ∀ (k : ℤ) (u : SuperVec ℤ n m),
      (nuVecPerm (m := m) hn ^ k) (u + constSuperVec c) =
        (nuVecPerm (m := m) hn ^ k) u + constSuperVec c := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hnu_pos, ih]
    | pred k ih =>
      intro u
      have h1 : ∀ w : SuperVec ℤ n m, (nuVecPerm (m := m) hn)⁻¹ (w + constSuperVec c) =
          (nuVecPerm (m := m) hn)⁻¹ w + constSuperVec c := by
        intro w
        apply (nuVecPerm (m := m) hn).injective
        rw [hnu_pos, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have heq : -(k : ℤ) - 1 = (-1) + -(k : ℤ) := by ring
      rw [heq, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h1]
  have heta_pos : ∀ (u : SuperVec ℤ n m), (etaVecPerm (n := n) hm) (u + constSuperVec c) =
      (etaVecPerm (n := n) hm) u + constSuperVec c := by
    intro u; ext idx <;> simp [etaVecPerm_def, constSuperVec_def]
  have heta : ∀ (k : ℤ) (u : SuperVec ℤ n m),
      (etaVecPerm (n := n) hm ^ k) (u + constSuperVec c) =
        (etaVecPerm (n := n) hm ^ k) u + constSuperVec c := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, heta_pos, ih]
    | pred k ih =>
      intro u
      have h1 : ∀ w : SuperVec ℤ n m, (etaVecPerm (n := n) hm)⁻¹ (w + constSuperVec c) =
          (etaVecPerm (n := n) hm)⁻¹ w + constSuperVec c := by
        intro w
        apply (etaVecPerm (n := n) hm).injective
        rw [heta_pos, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have heq : -(k : ℤ) - 1 = (-1) + -(k : ℤ) := by ring
      rw [heq, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h1]
  simp only [rotVec_def]
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hnu, heta]

/-- Map $X \times \mathbb{Z} \to \mathbb{Z}^{n|m}$ (for $0 < n$, $0 < m$, $\gcd(n, m) = 1$)
defined on $(\lambda, k)$ by decomposing $k = i n + j m$ and setting
$\eta^{-i}\nu^{-j} x(\lambda) + i\mathbf{n} + j\mathbf{m}$. -/
noncomputable def partIntToSuperVec {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (p : RectPartition n m × ℤ) : SuperVec ℤ n m :=
  let i := Classical.choose (bezout_decompose hcop p.2)
  let j := Classical.choose (Classical.choose_spec (bezout_decompose hcop p.2))
  rotVec hn hm (-i) (-j) (partToSuperVec p.1) + constSuperVec (i * (n : ℤ) + j * (m : ℤ))

theorem partIntToSuperVec_mk_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (lam : RectPartition n m) (i j : ℤ) :
    partIntToSuperVec hn hm hcop (lam, i * n + j * m) =
      rotVec hn hm (-i) (-j) (partToSuperVec lam) +
        constSuperVec (i * (n : ℤ) + j * (m : ℤ)) := by
  dsimp only [partIntToSuperVec]
  set i₀ := Classical.choose (bezout_decompose hcop (i * (n : ℤ) + j * (m : ℤ)))
  set j₀ := Classical.choose
    (Classical.choose_spec (bezout_decompose hcop (i * (n : ℤ) + j * (m : ℤ))))
  have hk : i * (n : ℤ) + j * (m : ℤ) = i₀ * (n : ℤ) + j₀ * (m : ℤ) :=
    Classical.choose_spec
      (Classical.choose_spec (bezout_decompose hcop (i * (n : ℤ) + j * (m : ℤ))))
  rw [← hk]
  congr 1
  obtain ⟨q₁, hq₁⟩ : (m : ℤ) ∣ i₀ - i :=
    (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_right ⟨j - j₀, by linarith⟩
  obtain ⟨q₂, hq₂⟩ : (n : ℤ) ∣ j - j₀ :=
    (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_right ⟨i₀ - i, by linarith⟩
  have hi_eq : -i₀ = (-q₁) * m + (-i) := by linarith
  have hj_eq : -j₀ = q₂ * n + (-j) := by linarith
  simp only [rotVec_def]
  rw [hi_eq, hj_eq, zpow_add, zpow_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    nuVecPerm_pow_mul_n hn, etaVecPerm_pow_mul_m hm]

theorem partIntToSuperVec_rel {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {p q : RectPartition n m × ℤ} (h : PartIntRel hn hm p q) :
    partIntToSuperVec hn hm hcop p = partIntToSuperVec hn hm hcop q := by
  induction h with
  | rel a b hab =>
    rcases a with ⟨lam, k⟩
    obtain ⟨i, j, rfl⟩ := bezout_decompose hcop k
    rcases hab with ⟨hrow, rfl⟩ | ⟨hcol, rfl⟩
    · have hk_shift : i * (n : ℤ) + j * (m : ℤ) + (m : ℤ) =
          i * (n : ℤ) + (j + 1) * (m : ℤ) := by ring
      rw [hk_shift, partIntToSuperVec_mk_eq, partIntToSuperVec_mk_eq]
      have hrow_id : partToSuperVec lam.rowDel =
          nuVecPerm hn (partToSuperVec lam) + constSuperVec (-(m : ℤ)) := by
        have h1 := partToSuperVec_rowDel hn lam hrow
        ext idx
        · have h1' := congrFun (congrArg Prod.fst h1) idx
          simp only [Prod.fst_add, Pi.add_apply, constSuperVec_def] at h1' ⊢
          linarith
        · have h1' := congrFun (congrArg Prod.snd h1) idx
          simp only [Prod.snd_add, Pi.add_apply, constSuperVec_def] at h1' ⊢
          linarith
      have hnu_inv : ∀ w : SuperVec ℤ n m,
          (nuVecPerm (m := m) hn)⁻¹ ((nuVecPerm (m := m) hn) w) = w :=
        fun w ↦ Equiv.symm_apply_apply (nuVecPerm hn) w
      have hcomm : (nuVecPerm (m := m) hn ^ (-(j + 1))) (nuVecPerm hn (partToSuperVec lam)) =
          (nuVecPerm hn ^ (-j)) (partToSuperVec lam) := by
        have heq : -(j + 1) = (-j) + (-1) := by ring
        rw [heq, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one, hnu_inv]
      have hrot_id : rotVec hn hm (-i) (-(j + 1)) (partToSuperVec lam.rowDel) =
          rotVec hn hm (-i) (-j) (partToSuperVec lam) + constSuperVec (-(m : ℤ)) := by
        rw [hrow_id, rotVec_add_const]
        simp only [rotVec_def]
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hcomm]
      rw [hrot_id]
      ext idx <;> simp [constSuperVec_def] <;> ring
    · have hk_shift : i * (n : ℤ) + j * (m : ℤ) + (n : ℤ) =
          (i + 1) * (n : ℤ) + j * (m : ℤ) := by ring
      rw [hk_shift, partIntToSuperVec_mk_eq, partIntToSuperVec_mk_eq]
      have hcol_id : partToSuperVec lam.colDel =
          etaVecPerm hm (partToSuperVec lam) + constSuperVec (-(n : ℤ)) := by
        have h1 := partToSuperVec_colDel hm lam hcol
        ext idx
        · have h1' := congrFun (congrArg Prod.fst h1) idx
          simp only [Prod.fst_add, Pi.add_apply, constSuperVec_def] at h1' ⊢
          linarith
        · have h1' := congrFun (congrArg Prod.snd h1) idx
          simp only [Prod.snd_add, Pi.add_apply, constSuperVec_def] at h1' ⊢
          linarith
      have heta_inv : ∀ w : SuperVec ℤ n m,
          (etaVecPerm (n := n) hm)⁻¹ ((etaVecPerm (n := n) hm) w) = w :=
        fun w ↦ Equiv.symm_apply_apply (etaVecPerm hm) w
      have hcomm : (etaVecPerm (n := n) hm ^ (-(i + 1)))
          ((nuVecPerm hn ^ (-j)) (etaVecPerm hm (partToSuperVec lam))) =
          (etaVecPerm hm ^ (-i)) ((nuVecPerm hn ^ (-j)) (partToSuperVec lam)) := by
        have hcomm1 : Commute (nuVecPerm (m := m) hn ^ (-j)) (etaVecPerm (n := n) hm) :=
          (etaVecPerm_comm_nuVecPerm hn hm).symm.zpow_left (-j)
        have hcomm_app : (nuVecPerm (m := m) hn ^ (-j)) (etaVecPerm hm (partToSuperVec lam)) =
            etaVecPerm hm ((nuVecPerm (m := m) hn ^ (-j)) (partToSuperVec lam)) :=
          DFunLike.congr_fun hcomm1 (partToSuperVec lam)
        rw [hcomm_app]
        have heq : -(i + 1) = (-i) + (-1) := by ring
        rw [heq, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one, heta_inv]
      have hrot_id : rotVec hn hm (-(i + 1)) (-j) (partToSuperVec lam.colDel) =
          rotVec hn hm (-i) (-j) (partToSuperVec lam) + constSuperVec (-(n : ℤ)) := by
        rw [hcol_id, rotVec_add_const]
        simp only [rotVec_def]
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hcomm]
      rw [hrot_id]
      ext idx <;> simp [constSuperVec_def] <;> ring
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- When $0 < n$, $0 < m$, and $\gcd(n, m) = 1$, the quotient map
$\hat{x} : [X \times \mathbb{Z}] \to \mathbb{Z}^{n|m}$ sending $[\lambda, i n + j m]$ to
$\eta^{-i}\nu^{-j} x(\lambda) + i\mathbf{n} + j\mathbf{m}$. -/
noncomputable def quotToSuperVec {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) : PartIntQuot n m hn hm → SuperVec ℤ n m :=
  Quot.lift (partIntToSuperVec hn hm hcop) (fun _ _ h ↦ partIntToSuperVec_rel hn hm hcop h)

@[simp]
theorem quotToSuperVec_mk {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (lam : RectPartition n m) (i j : ℤ) :
    quotToSuperVec hn hm hcop (mkPartIntClass hn hm lam (i * n + j * m)) =
      rotVec hn hm (-i) (-j) (partToSuperVec lam) +
        constSuperVec (i * (n : ℤ) + j * (m : ℤ)) :=
  partIntToSuperVec_mk_eq hn hm hcop lam i j

theorem rotVec_mem_svHyperplane_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (i j : ℤ) (v : SuperVec ℤ n m) (r : IsoRoot n m) :
    rotVec hn hm (-i) (-j) v ∈ svHyperplane n m r ↔
      v ∈ svHyperplane n m (rotRoot hn hm i j r) := by
  simp only [svHyperplane_def, Set.mem_ofPred_eq, rotRoot_isPos]
  rw [rotVec_superForm_root hn hm i j v r]

/-- When $0 < n$, $0 < m$, and $\gcd(n, m) = 1$, for any root $r \in \Delta_{\mathrm{iso}}$
and class $s = [\lambda, in + jm] \in [X \times \mathbb{Z}]$, one has $s \in \mathcal{X}_r$
if and only if $\hat{x}(s) \in \Pi_r$. -/
theorem quotToSuperVec_mem_equivClassDomain_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (lam : RectPartition n m) (i j : ℤ) (r : IsoRoot n m) :
    mkPartIntClass hn hm lam (i * n + j * m) ∈ equivClassDomain hn hm r ↔
      quotToSuperVec hn hm hcop (mkPartIntClass hn hm lam (i * n + j * m)) ∈
        svHyperplane n m r := by
  rw [quotToSuperVec_mk, svHyperplane_add_const, rotVec_mem_svHyperplane_iff]
  constructor
  · rintro ⟨lam', i', j', heq_q, hlam'⟩
    have hrel : PartIntRel hn hm (lam, i * n + j * m) (lam', i' * n + j' * m) :=
      partIntRel_of_mk_eq hn hm heq_q
    have hvec_eq := partIntToSuperVec_rel hn hm hcop hrel
    rw [partIntToSuperVec_mk_eq, partIntToSuperVec_mk_eq] at hvec_eq
    have hmem' : rotVec hn hm (-i') (-j') (partToSuperVec lam') +
        constSuperVec (i' * (n : ℤ) + j' * (m : ℤ)) ∈ svHyperplane n m r := by
      rw [svHyperplane_add_const, rotVec_mem_svHyperplane_iff]
      rcases hβ : rotRoot hn hm i' j' r with ⟨b, r₀, s₀⟩
      rw [hβ] at hlam'
      cases b
      · rw [← IsoRoot.neg_def r₀ s₀]
        simp only [cornerDomain_def, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hlam'
        exact partToSuperVec_mem_svHyperplane_of_inner hlam'
      · rw [← IsoRoot.pos_def r₀ s₀]
        simp only [cornerDomain_def, ↓reduceIte, Set.mem_ofPred_eq] at hlam'
        exact partToSuperVec_mem_svHyperplane_of_outer hlam'
    rw [← hvec_eq, svHyperplane_add_const, rotVec_mem_svHyperplane_iff] at hmem'
    exact hmem'
  · intro hmem
    rcases hβ : rotRoot hn hm i j r with ⟨b, r₀, s₀⟩
    rw [hβ] at hmem
    cases b
    · rw [← IsoRoot.neg_def r₀ s₀] at hmem
      rcases (partToSuperVec_mem_svHyperplane_neg_iff hn hm hcop lam r₀ s₀).mp hmem with
        hinner | ⟨hr0, hs0, hrow_empty, hcol_empty⟩
      · refine ⟨lam, i, j, rfl, ?_⟩
        rw [hβ]
        exact hinner
      · have heq_class : mkPartIntClass hn hm lam (i * n + j * m) =
            mkPartIntClass hn hm lam.rowIns (i * n + (j - 1) * m) := by
          have h1 := Quot.sound (partIntRel_rowIns hn hm hrow_empty (i * n + j * m))
          have hk : i * (n : ℤ) + j * (m : ℤ) - (m : ℤ) =
              i * (n : ℤ) + (j - 1) * (m : ℤ) := by ring
          rw [hk] at h1
          exact h1
        refine ⟨lam.rowIns, i, j - 1, heq_class, ?_⟩
        have hrot_step : rotRoot hn hm i (j - 1) r =
            IsoRoot.neg ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
          have h1 : rotRoot hn hm i (j - 1) r = (nuRootPerm hn)⁻¹ (rotRoot hn hm i j r) := by
            simp only [rotRoot_def]
            have heq_j : j - 1 = (-1) + j := by ring
            have hcomm_base : Commute (etaRootPerm (n := n) hm) (nuRootPerm (m := m) hn) := by
              ext x <;> rfl
            have hcomm : Commute (etaRootPerm (n := n) hm ^ i) ((nuRootPerm (m := m) hn)⁻¹) :=
              (hcomm_base.zpow_left i).inv_right
            have hcomm_app : ∀ x, (etaRootPerm (n := n) hm ^ i) ((nuRootPerm (m := m) hn)⁻¹ x) =
                (nuRootPerm (m := m) hn)⁻¹ ((etaRootPerm (n := n) hm ^ i) x) :=
              fun x ↦ DFunLike.congr_fun hcomm x
            rw [heq_j, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hcomm_app]
          rw [h1, hβ]
          apply (nuRootPerm (m := m) hn).injective
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          simp only [nuRootPerm_def, IsoRoot.neg_def, nuIdxInv_def]
          ext
          · rfl
          · change (r₀ : ℕ) = (n - 1 + 1) % n
            rw [hr0, Nat.sub_add_cancel hn, Nat.mod_self]
          · exact hs0
        rw [hrot_step]
        simp only [cornerDomain_def, IsoRoot.neg_def, Bool.false_eq_true, ↓reduceIte,
          Set.mem_ofPred_eq]
        refine ⟨?_, ?_⟩
        · have hrev : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).rev = ⟨0, hn⟩ := by
            ext; simp [Fin.val_rev]; omega
          rw [hrev, RectPartition.rowIns_parts]
          simp only [↓reduceIte]
          omega
        · have hdel := RectPartition.conjPart_rowDel_parts hn
            (RectPartition.rowIns_isRowFull hn lam) ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
          rw [RectPartition.rowDel_rowIns hn hrow_empty] at hdel
          have hc0 : (RectPartition.conjPart lam).parts ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = 0 :=
            hcol_empty
          simp only [hc0] at hdel
          have hpos : 1 ≤ (RectPartition.conjPart lam.rowIns).parts
              ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
            apply (RectPartition.lt_parts_iff_lt_conjPart lam.rowIns ⟨0, hn⟩
              ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).mp
            rw [RectPartition.rowIns_isRowFull hn lam]
            omega
          dsimp only
          omega
    · rw [← IsoRoot.pos_def r₀ s₀] at hmem
      rcases (partToSuperVec_mem_svHyperplane_pos_iff hn hm hcop lam r₀ s₀).mp hmem with
        houter | ⟨hr_n1, hs0, hrow_full, hcol_full⟩
      · refine ⟨lam, i, j, rfl, ?_⟩
        rw [hβ]
        exact houter
      · have heq_class : mkPartIntClass hn hm lam (i * n + j * m) =
            mkPartIntClass hn hm lam.rowDel (i * n + (j + 1) * m) := by
          have h1 := Quot.sound (partIntRel_rowDel hn hm hrow_full (i * n + j * m))
          have hk : i * (n : ℤ) + j * (m : ℤ) + (m : ℤ) =
              i * (n : ℤ) + (j + 1) * (m : ℤ) := by ring
          rw [hk] at h1
          exact h1
        refine ⟨lam.rowDel, i, j + 1, heq_class, ?_⟩
        have hrot_step : rotRoot hn hm i (j + 1) r =
            IsoRoot.pos ⟨0, hn⟩ ⟨0, hm⟩ := by
          have h1 : rotRoot hn hm i (j + 1) r = (nuRootPerm hn) (rotRoot hn hm i j r) := by
            simp only [rotRoot_def]
            have heq_j : j + 1 = 1 + j := by ring
            have hcomm_base : Commute (etaRootPerm (n := n) hm) (nuRootPerm (m := m) hn) := by
              ext x <;> rfl
            have hcomm : Commute (etaRootPerm (n := n) hm ^ i) (nuRootPerm (m := m) hn) :=
              hcomm_base.zpow_left i
            have hcomm_app : ∀ x, (etaRootPerm (n := n) hm ^ i) ((nuRootPerm (m := m) hn) x) =
                (nuRootPerm (m := m) hn) ((etaRootPerm (n := n) hm ^ i) x) :=
              fun x ↦ DFunLike.congr_fun hcomm x
            rw [heq_j, zpow_add, zpow_one, Equiv.Perm.mul_apply, hcomm_app]
          rw [h1, hβ]
          simp only [nuRootPerm_def, IsoRoot.pos_def, nuIdxInv_def]
          ext
          · rfl
          · change (r₀.1 + 1) % n = 0
            rw [hr_n1, Nat.sub_add_cancel hn, Nat.mod_self]
          · exact hs0
        rw [hrot_step]
        simp only [cornerDomain_def, IsoRoot.pos_def, ↓reduceIte, Set.mem_ofPred_eq]
        refine ⟨?_, ?_⟩
        · have hrev : (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
            ext; simp [Fin.val_rev]
          rw [hrev]
          exact RectPartition.rowDel_isRowEmpty hn lam
        · rw [RectPartition.conjPart_rowDel_parts hn hrow_full ⟨0, hm⟩]
          have hc_n : (RectPartition.conjPart lam).parts ⟨0, hm⟩ = n := hcol_full
          rw [hc_n]
          rfl

/-- Step equivariance of $\hat{x}$: when $0 < n$, $0 < m$, $\gcd(n, m) = 1$,
$\alpha \in \Delta_{\mathrm{iso}}$, and $s \in \mathcal{X}_\alpha$, one has
$\hat{x}(s) \in \Pi_\alpha$ and $\hat{x}(T_\alpha(s)) = \tau_\alpha(\hat{x}(s))$. -/
theorem quotToSuperVec_equivClassStep {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {r : IsoRoot n m} {s : PartIntQuot n m hn hm}
    (hs : s ∈ equivClassDomain hn hm r) :
    quotToSuperVec hn hm hcop s ∈ svHyperplane n m r ∧
      quotToSuperVec hn hm hcop (equivClassStep hn hm r s) =
        svStep r (quotToSuperVec hn hm hcop s) := by
  rcases hs with ⟨lam, i, j, rfl, hlam⟩
  refine ⟨(quotToSuperVec_mem_equivClassDomain_iff hn hm hcop lam i j r).mp
    ⟨lam, i, j, rfl, hlam⟩, ?_⟩
  rw [equivClassStep_mk hn hm hcop hlam, quotToSuperVec_mk, quotToSuperVec_mk,
    partToSuperVec_cornerStep hlam, svStep_add_const, svStep_rotVec_neg]

end MapXHat

section BijectivityAndMainTheorem

/-- For $0 < n$, $0 < m$, and $\gcd(n, m) = 1$, $|Y(x(\lambda))| = 1$ if and only if
$\lambda = (m^r, 0^{n-r})$ for some $r < n$, $\lambda = (s^n)$ for some $0 < s < m$, or
$\lambda = (m^n)$ (`RectPartition.full n m`). -/
theorem zeroEntrySet_singleton_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (lam : RectPartition n m) :
    (zeroEntrySet (partToSuperVec lam)).card = 1 ↔
      (∃ r < n, ∀ q : Fin n, lam.parts q = if q.1 < r then m else 0) ∨
        (∃ s, 0 < s ∧ s < m ∧ ∀ q : Fin n, lam.parts q = s) ∨
        lam = RectPartition.full n m := by
  constructor
  · intro hcard1
    by_cases hfull : lam = RectPartition.full n m
    · exact Or.inr (Or.inr hfull)
    · have hsub_lam : outerCornerSet lam ⊆ zeroEntrySet (partToSuperVec lam) := by
        intro ⟨r, s⟩ hrs
        simp only [outerCornerSet_def, Finset.mem_filter, Finset.mem_univ, true_and] at hrs
        simp only [zeroEntrySet_def, Finset.mem_filter, Finset.mem_univ, true_and]
        exact partToSuperVec_mem_svHyperplane_of_outer hrs
      have hne_out : (outerCornerSet lam).Nonempty :=
        outerCornerSet_nonempty_of_ne_full hn hfull
      have hcard_out_le : (outerCornerSet lam).card ≤ 1 := by
        calc
          (outerCornerSet lam).card ≤ (zeroEntrySet (partToSuperVec lam)).card :=
            Finset.card_le_card hsub_lam
          _ = 1 := hcard1
      have hcard_out1 : (outerCornerSet lam).card = 1 :=
        le_antisymm hcard_out_le (Finset.card_pos.mpr hne_out)
      have hout_eq_zero : outerCornerSet lam = zeroEntrySet (partToSuperVec lam) :=
        Finset.eq_of_subset_of_card_le hsub_lam (by omega)
      obtain ⟨⟨i₀, j₀⟩, hsingleton⟩ := Finset.card_eq_one.mp hcard_out1
      have hnot_hook : ¬ (lam.IsRowFull hn ∧ lam.IsColFull hm) := by
        rintro ⟨hrow_f, hcol_f⟩
        have hmem_z : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ⟨0, hm⟩) ∈
            zeroEntrySet (partToSuperVec lam) := by
          simp only [zeroEntrySet_def, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (partToSuperVec_mem_svHyperplane_pos_iff hn hm hcop lam _ _).mpr
            (Or.inr ⟨rfl, rfl, hrow_f, hcol_f⟩)
        rw [← hout_eq_zero, hsingleton, Finset.mem_singleton] at hmem_z
        have houter0 : lam.IsOuterCorner ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨0, hm⟩ := by
          have hm0 : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ⟨0, hm⟩) ∈ outerCornerSet lam := by
            rw [hsingleton, Finset.mem_singleton]
            exact hmem_z
          exact (Finset.mem_filter.mp hm0).2
        have hrev0 : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).rev = ⟨0, hn⟩ := by
          ext; simp [Fin.val_rev]; omega
        have hp0 : lam.parts ⟨0, hn⟩ = 0 := by
          have := houter0.1; rw [hrev0] at this; exact this
        have hpm : lam.parts ⟨0, hn⟩ = m := hrow_f
        omega
      by_cases hlast0 : lam.parts ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0
      · left
        let r : ℕ := (RectPartition.conjPart lam).parts ⟨0, hm⟩
        have hr_lt : r < n := by
          have hle := (RectPartition.conjPart lam).le_cols ⟨0, hm⟩
          have hne_n : r ≠ n := by
            intro heq
            have h1 := (RectPartition.isColFull_iff_last_pos hn hm lam).mp heq
            omega
          omega
        let i₁ : Fin n := ⟨n - 1 - r, by omega⟩
        have hrev_i₁ : i₁.rev = ⟨r, hr_lt⟩ := by
          ext; simp [i₁, Fin.val_rev]; omega
        have houter₁ : lam.IsOuterCorner i₁ ⟨0, hm⟩ := by
          refine ⟨?_, ?_⟩
          · rw [hrev_i₁]
            by_contra hne0
            have hlt_c := (RectPartition.lt_parts_iff_lt_conjPart lam ⟨r, hr_lt⟩ ⟨0, hm⟩).mp
              (Nat.pos_of_ne_zero hne0)
            change r < r at hlt_c
            omega
          · change r = n - 1 - (n - 1 - r)
            omega
        have hi₀j₀ : (i₀, j₀) = (i₁, ⟨0, hm⟩) := by
          have hm1 : (i₁, ⟨0, hm⟩) ∈ outerCornerSet lam :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, houter₁⟩
          rw [hsingleton, Finset.mem_singleton] at hm1
          exact hm1.symm
        refine ⟨r, hr_lt, fun q ↦ ?_⟩
        split_ifs with hqr
        · by_contra hne_m
          have hlt_m : lam.parts q < m := lt_of_le_of_ne (lam.le_cols q) hne_m
          let S := Finset.univ.filter (fun k : Fin n ↦ lam.parts k < m)
          have hS : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_m⟩⟩
          let k₀ := S.min' hS
          have hk₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
          have hk₀_lt : lam.parts k₀ < m := hk₀_mem.2
          have hk₀_le_q : k₀.1 ≤ q.1 :=
            Finset.min'_le S q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_m⟩)
          let s_k : Fin m := ⟨lam.parts k₀, hk₀_lt⟩
          have houter_k : lam.IsOuterCorner k₀.rev s_k := by
            refine ⟨by simp [s_k], ?_⟩
            have hle_c : (RectPartition.conjPart lam).parts s_k ≤ k₀.1 := by
              by_contra hgt
              have hlt := (RectPartition.lt_parts_iff_lt_conjPart lam k₀ s_k).mpr
                (Nat.not_le.mp hgt)
              dsimp only [s_k] at hlt
              omega
            have hge_c : k₀.1 ≤ (RectPartition.conjPart lam).parts s_k := by
              by_cases hk0 : k₀.1 = 0
              · omega
              · let k_prev : Fin n := ⟨k₀.1 - 1, by omega⟩
                have hnot_s : k_prev ∉ S := by
                  intro hmem
                  have hmin := Finset.min'_le S k_prev hmem
                  change k₀.1 ≤ k_prev.1 at hmin
                  dsimp only [k_prev] at hmin
                  omega
                have hprev_m : lam.parts k_prev = m := by
                  have hle_p := lam.le_cols k_prev
                  have hnot_lt : ¬ lam.parts k_prev < m :=
                    fun hlt ↦ hnot_s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
                  omega
                have hlt_c := (RectPartition.lt_parts_iff_lt_conjPart lam k_prev s_k).mp
                  (by dsimp only [s_k]; rw [hprev_m]; exact hk₀_lt)
                dsimp only [k_prev] at hlt_c
                omega
            have hrev_k : n - 1 - k₀.rev.1 = k₀.1 := by
              simp only [Fin.val_rev]; have := k₀.2; omega
            exact hrev_k ▸ le_antisymm hle_c hge_c
          have hmem_k : (k₀.rev, s_k) ∈ outerCornerSet lam :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, houter_k⟩
          rw [hsingleton, Finset.mem_singleton, hi₀j₀, Prod.mk.injEq] at hmem_k
          have hk₀_eq_i₁ : k₀ = i₁.rev := by
            have := congrArg Fin.rev hmem_k.1
            simpa using this
          rw [hk₀_eq_i₁, hrev_i₁] at hk₀_le_q
          change r ≤ q.1 at hk₀_le_q
          omega
        · have hle_r : lam.parts q ≤ lam.parts ⟨r, hr_lt⟩ :=
            lam.antitone (show (⟨r, hr_lt⟩ : Fin n) ≤ q by simp only [Fin.le_def]; omega)
          have hr0 : lam.parts ⟨r, hr_lt⟩ = 0 := by
            have := houter₁.1; rw [hrev_i₁] at this; exact this
          omega
      · right; left
        have hnot_row_full : ¬ lam.IsRowFull hn := by
          intro hrow_f
          apply hnot_hook
          refine ⟨hrow_f, ?_⟩
          rw [RectPartition.isColFull_iff_last_pos hn hm]
          omega
        let s : ℕ := lam.parts ⟨0, hn⟩
        have hs_lt : s < m := lt_of_le_of_ne (lam.le_cols ⟨0, hn⟩) hnot_row_full
        have hs_pos : 0 < s := by
          by_contra hs0
          have hanti := lam.antitone (show (⟨0, hn⟩ : Fin n) ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
            from Nat.zero_le _)
          omega
        have houter₁ : lam.IsOuterCorner ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨s, hs_lt⟩ := by
          refine ⟨?_, ?_⟩
          · have hrev0 : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).rev = ⟨0, hn⟩ := by
              ext; simp [Fin.val_rev]; omega
            rw [hrev0]
          · simp only [RectPartition.conjPart_def]
            have hempty : Finset.univ.filter (fun k : Fin n ↦ s < lam.parts k) = ∅ := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_lt]
              exact lam.antitone (show (⟨0, hn⟩ : Fin n) ≤ k from Nat.zero_le k.1)
            rw [hempty, Finset.card_empty]
            omega
        have hi₀j₀ : (i₀, j₀) = (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ⟨s, hs_lt⟩) := by
          have hm1 : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ⟨s, hs_lt⟩) ∈ outerCornerSet lam :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, houter₁⟩
          rw [hsingleton, Finset.mem_singleton] at hm1
          exact hm1.symm
        refine ⟨s, hs_pos, hs_lt, fun q ↦ ?_⟩
        apply le_antisymm (lam.antitone (show (⟨0, hn⟩ : Fin n) ≤ q from Nat.zero_le q.1))
        by_contra hlt_s
        push Not at hlt_s
        let S := Finset.univ.filter (fun k : Fin n ↦ lam.parts k < s)
        have hS : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_s⟩⟩
        let k₀ := S.min' hS
        have hk₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
        have hk₀_lt : lam.parts k₀ < s := hk₀_mem.2
        have hk₀_ne0 : k₀.1 ≠ 0 := by
          intro hk0
          have hk_eq : k₀ = ⟨0, hn⟩ := Fin.ext hk0
          rw [hk_eq] at hk₀_lt
          exact Nat.lt_irrefl _ hk₀_lt
        let s_k : Fin m := ⟨lam.parts k₀, lt_trans hk₀_lt hs_lt⟩
        have houter_k : lam.IsOuterCorner k₀.rev s_k := by
          refine ⟨by simp [s_k], ?_⟩
          have hle_c : (RectPartition.conjPart lam).parts s_k ≤ k₀.1 := by
            by_contra hgt
            have hlt := (RectPartition.lt_parts_iff_lt_conjPart lam k₀ s_k).mpr
              (Nat.not_le.mp hgt)
            dsimp only [s_k] at hlt
            omega
          have hge_c : k₀.1 ≤ (RectPartition.conjPart lam).parts s_k := by
            let k_prev : Fin n := ⟨k₀.1 - 1, by omega⟩
            have hnot_s : k_prev ∉ S := by
              intro hmem
              have hmin := Finset.min'_le S k_prev hmem
              change k₀.1 ≤ k_prev.1 at hmin
              dsimp only [k_prev] at hmin
              omega
            have hprev_ge : s ≤ lam.parts k_prev :=
              Nat.not_lt.mp (fun hlt ↦ hnot_s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
            have hlt_c := (RectPartition.lt_parts_iff_lt_conjPart lam k_prev s_k).mp
              (by dsimp only [s_k]; omega)
            dsimp only [k_prev] at hlt_c
            omega
          have hrev_k : n - 1 - k₀.rev.1 = k₀.1 := by
            simp only [Fin.val_rev]; have := k₀.2; omega
          exact hrev_k ▸ le_antisymm hle_c hge_c
        have hmem_k : (k₀.rev, s_k) ∈ outerCornerSet lam :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, houter_k⟩
        rw [hsingleton, Finset.mem_singleton, hi₀j₀, Prod.mk.injEq] at hmem_k
        have hk₀_eq0 : k₀ = ⟨0, hn⟩ := by
          have hrev_eq := congrArg Fin.rev hmem_k.1
          simp only [Fin.rev_rev] at hrev_eq
          rw [hrev_eq]
          ext
          simp only [Fin.val_rev]
          omega
        rw [hk₀_eq0] at hk₀_lt
        exact Nat.lt_irrefl _ hk₀_lt
  · rintro (⟨r, hr, hparts⟩ | ⟨s, hs0, hsm, hparts⟩ | rfl)
    · have hconj : ∀ j : Fin m, (RectPartition.conjPart lam).parts j = r := by
        intro j
        simp only [RectPartition.conjPart_def]
        have hfilt : Finset.univ.filter (fun q : Fin n ↦ j.1 < lam.parts q) =
            Finset.univ.filter (fun q : Fin n ↦ q.1 < r) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hparts q]
          split_ifs <;> have := j.2 <;> omega
        rw [hfilt]
        calc
          (Finset.univ.filter (fun q : Fin n ↦ q.1 < r)).card
            = (Finset.range r).card := by
                refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
                · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                  exact Finset.mem_range.mpr hq
                · intro _ _ _ _ h; exact Fin.ext h
                · intro a ha; rw [Finset.mem_range] at ha
                  exact ⟨⟨a, lt_trans ha hr⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
          _ = r := Finset.card_range r
      have hset : zeroEntrySet (partToSuperVec lam) = {(⟨n - 1 - r, by omega⟩, ⟨0, hm⟩)} := by
        ext ⟨i, j⟩
        simp only [zeroEntrySet_def, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Prod.mk.injEq]
        rw [partToSuperVec_mem_svHyperplane_pos_iff hn hm hcop]
        constructor
        · rintro (houter | ⟨_, _, hrow_f, hcol_f⟩)
          · have hc := houter.2
            rw [hconj j] at hc
            have hi := i.2
            have hi_eq : i.1 = n - 1 - r := by omega
            have hr_eq : lam.parts i.rev = j.1 := houter.1
            have hrev_not : ¬ i.rev.1 < r := by simp only [Fin.val_rev]; omega
            rw [hparts i.rev] at hr_eq
            simp only [hrev_not, ↓reduceIte] at hr_eq
            exact ⟨Fin.ext hi_eq, Fin.ext hr_eq.symm⟩
          · have hrow0 : lam.parts ⟨0, hn⟩ = m := hrow_f
            rw [hparts ⟨0, hn⟩] at hrow0
            split_ifs at hrow0 with hr0
            · have hcol_n : (RectPartition.conjPart lam).parts ⟨0, hm⟩ = n := hcol_f
              rw [hconj ⟨0, hm⟩] at hcol_n
              omega
            · omega
        · rintro ⟨rfl, rfl⟩
          left
          refine ⟨?_, ?_⟩
          · rw [hparts]
            have hrev_not : ¬ (⟨n - 1 - r, by omega⟩ : Fin n).rev.1 < r := by
              simp only [Fin.val_rev]; omega
            simp only [hrev_not, ↓reduceIte]
          · rw [hconj ⟨0, hm⟩]
            dsimp only [Fin.rev]
            omega
      rw [hset, Finset.card_singleton]
    · have hset : zeroEntrySet (partToSuperVec lam) =
          {(⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ⟨s, hsm⟩)} := by
        ext ⟨i, j⟩
        simp only [zeroEntrySet_def, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Prod.mk.injEq]
        rw [partToSuperVec_mem_svHyperplane_pos_iff hn hm hcop]
        constructor
        · rintro (houter | ⟨_, _, hrow_f, _⟩)
          · have hr_eq : lam.parts i.rev = j.1 := houter.1
            rw [hparts i.rev] at hr_eq
            have hj_eq : j = ⟨s, hsm⟩ := Fin.ext hr_eq.symm
            have hc_eq := houter.2
            rw [hj_eq] at hc_eq
            have hc0 : (RectPartition.conjPart lam).parts ⟨s, hsm⟩ = 0 := by
              simp only [RectPartition.conjPart_def]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro q _; rw [hparts q]; omega
            rw [hc0] at hc_eq
            have hi := i.2
            exact ⟨Fin.ext (by dsimp only; omega), hj_eq⟩
          · have hrow_m : lam.parts ⟨0, hn⟩ = m := hrow_f
            rw [hparts ⟨0, hn⟩] at hrow_m
            omega
        · rintro ⟨rfl, rfl⟩
          left
          refine ⟨by rw [hparts], ?_⟩
          simp only [RectPartition.conjPart_def]
          rw [Nat.sub_self, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro q _; rw [hparts q]; omega
      rw [hset, Finset.card_singleton]
    · have hset : zeroEntrySet (partToSuperVec (RectPartition.full n m)) =
          {(⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ⟨0, hm⟩)} := by
        ext ⟨i, j⟩
        simp only [zeroEntrySet_def, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Prod.mk.injEq]
        rw [partToSuperVec_mem_svHyperplane_pos_iff hn hm hcop]
        constructor
        · rintro (houter | ⟨hi, hj, _, _⟩)
          · have hr := houter.1
            simp only [RectPartition.full_def] at hr
            have hj := j.2
            omega
          · exact ⟨Fin.ext hi, Fin.ext hj⟩
        · rintro ⟨rfl, rfl⟩
          right
          refine ⟨rfl, rfl, rfl, ?_⟩
          simp only [RectPartition.IsColFull_def]
          rw [RectPartition.conjPart_full]
          rfl
      rw [hset, Finset.card_singleton]

private def superVecSum {n m : ℕ} (v : SuperVec ℤ n m) : ℤ :=
  (∑ a : Fin n, v.1 a) + (∑ b : Fin m, v.2 b)

private theorem superVecSum_add_const {n m : ℕ} (v : SuperVec ℤ n m) (c : ℤ) :
    superVecSum (v + constSuperVec c) = superVecSum v + ((n : ℤ) + (m : ℤ)) * c := by
  simp only [superVecSum, Prod.fst_add, Prod.snd_add, Pi.add_apply, constSuperVec_def,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem superVecSum_rotVec {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (i j : ℤ) (v : SuperVec ℤ n m) :
    superVecSum (rotVec hn hm i j v) = superVecSum v := by
  have hnu_step : ∀ u : SuperVec ℤ n m, superVecSum (nuVecPerm hn u) = superVecSum u := by
    intro u
    simp only [superVecSum, nuVecPerm_def]
    congr 1
    refine Finset.sum_bij (fun a _ ↦ nuIdx hn a) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ _ a₂ _ h
      have h' := congrArg (nuIdxInv hn) h
      simpa [nuIdxInv_nuIdx] using h'
    · intro b _
      exact ⟨nuIdxInv hn b, Finset.mem_univ _, nuIdx_nuIdxInv hn b⟩
    · intro _ _; rfl
  have heta_step : ∀ u : SuperVec ℤ n m, superVecSum (etaVecPerm hm u) = superVecSum u := by
    intro u
    simp only [superVecSum, etaVecPerm_def]
    congr 1
    refine Finset.sum_bij (fun b _ ↦ etaIdx hm b) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro b₁ _ b₂ _ h
      have h' := congrArg (etaIdxInv hm) h
      simpa [etaIdxInv_etaIdx] using h'
    · intro b _
      exact ⟨etaIdxInv hm b, Finset.mem_univ _, etaIdx_etaIdxInv hm b⟩
    · intro _ _; rfl
  have hnu_inv : ∀ u : SuperVec ℤ n m,
      (nuVecPerm (m := m) hn) ((nuVecPerm (m := m) hn)⁻¹ u) = u :=
    fun u ↦ Equiv.apply_symm_apply (nuVecPerm hn) u
  have heta_inv : ∀ u : SuperVec ℤ n m,
      (etaVecPerm (n := n) hm) ((etaVecPerm (n := n) hm)⁻¹ u) = u :=
    fun u ↦ Equiv.apply_symm_apply (etaVecPerm hm) u
  have hnu : ∀ (k : ℤ) (u : SuperVec ℤ n m),
      superVecSum ((nuVecPerm (m := m) hn ^ k) u) = superVecSum u := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hnu_step]
    | pred k ih =>
      intro u
      have heq : -(k : ℤ) - 1 = (-1) + -(k : ℤ) := by ring
      rw [heq, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      have h1 := hnu_step ((nuVecPerm hn)⁻¹ ((nuVecPerm hn ^ (-(k : ℤ))) u))
      rw [hnu_inv] at h1
      rw [← h1, ih]
  have heta : ∀ (k : ℤ) (u : SuperVec ℤ n m),
      superVecSum ((etaVecPerm (n := n) hm ^ k) u) = superVecSum u := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, heta_step]
    | pred k ih =>
      intro u
      have heq : -(k : ℤ) - 1 = (-1) + -(k : ℤ) := by ring
      rw [heq, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      have h1 := heta_step ((etaVecPerm hm)⁻¹ ((etaVecPerm hm ^ (-(k : ℤ))) u))
      rw [heta_inv] at h1
      rw [← h1, ih]
  simp only [rotVec_def]
  rw [Equiv.Perm.mul_apply, heta, hnu]

private theorem superVecSum_partToSuperVec_sub_baseLambda0 {n m : ℕ} (lam : RectPartition n m) :
    superVecSum (partToSuperVec lam) - superVecSum (baseLambda0 n m) =
      ((n : ℤ) + (m : ℤ)) * (lam.card : ℤ) := by
  have hconj_card : (RectPartition.conjPart lam).card = lam.card := by
    simp only [RectPartition.card_def, RectPartition.conjPart_def]
    calc
      ∑ j : Fin m, (Finset.univ.filter (fun i : Fin n ↦ j.1 < lam.parts i)).card
        = ∑ j : Fin m, ∑ i : Fin n, if j.1 < lam.parts i then 1 else 0 := by
            simp only [Finset.card_filter]
      _ = ∑ i : Fin n, ∑ j : Fin m, if j.1 < lam.parts i then 1 else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, (Finset.univ.filter (fun j : Fin m ↦ j.1 < lam.parts i)).card := by
            simp only [Finset.card_filter]
      _ = ∑ i : Fin n, lam.parts i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            calc
              (Finset.univ.filter (fun j : Fin m ↦ j.1 < lam.parts i)).card
                = (Finset.range (lam.parts i)).card := by
                    refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
                    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                      exact Finset.mem_range.mpr hj
                    · intro _ _ _ _ h; exact Fin.ext h
                    · intro a ha; rw [Finset.mem_range] at ha
                      exact ⟨⟨a, lt_of_lt_of_le ha (lam.le_cols i)⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
              _ = lam.parts i := Finset.card_range _
  have hsum_lam : ∑ a : Fin n, (lam.parts a.rev : ℤ) = (lam.card : ℤ) := by
    have hrev := Equiv.sum_comp (Fin.revPerm (n := n)) (fun a : Fin n ↦ (lam.parts a : ℤ))
    simpa [RectPartition.card_def] using hrev
  have hsum_conj : ∑ b : Fin m, ((RectPartition.conjPart lam).parts b : ℤ) = (lam.card : ℤ) := by
    have hcast := congrArg (Nat.cast : ℕ → ℤ) hconj_card
    simpa [RectPartition.card_def] using hcast
  simp only [superVecSum, partToSuperVec_def, baseLambda0_def]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_lam, hsum_conj]
  ring

/-- For $0 < n$, $0 < m$, $\gcd(n, m) = 1$, and $k \in \mathbb{Z}$, the fiber of $\hat{x}$
over $\Lambda_0 + kmn\mathbf{1}$ consists solely of $[\emptyset, kmn]$. -/
theorem quotToSuperVec_unique_of_baseLambda0_shift {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (k : ℤ) (s : PartIntQuot n m hn hm)
    (hs : quotToSuperVec hn hm hcop s =
      baseLambda0 n m + constSuperVec (k * ((m : ℤ) * (n : ℤ)))) :
    s = mkPartIntClass hn hm (RectPartition.empty n m) (k * ((m : ℤ) * (n : ℤ))) := by
  have hrot_cancel : ∀ (a b : ℤ) (x : IsoRoot n m),
      rotRoot hn hm a b (rotRoot hn hm (-a) (-b) x) = x := by
    intro a b x
    simp only [rotRoot_def]
    have hcomm_base : Commute (etaRootPerm (n := n) hm) (nuRootPerm (m := m) hn) := by
      ext y <;> rfl
    have hcomm : Commute (nuRootPerm (m := m) hn ^ b) (etaRootPerm (n := n) hm ^ (-a)) :=
      (hcomm_base.zpow_zpow (-a) b).symm
    have hcomm_app : ∀ y, (nuRootPerm (m := m) hn ^ b) ((etaRootPerm (n := n) hm ^ (-a)) y) =
        (etaRootPerm (n := n) hm ^ (-a)) ((nuRootPerm (m := m) hn ^ b) y) :=
      fun y ↦ DFunLike.congr_fun hcomm y
    rw [hcomm_app, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.coe_one, id_eq, ← Equiv.Perm.mul_apply, ← zpow_add,
      add_neg_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq]
  induction s using Quot.ind with
  | mk p =>
    rcases p with ⟨lam, d⟩
    obtain ⟨i, j, rfl⟩ := bezout_decompose hcop d
    change quotToSuperVec hn hm hcop (mkPartIntClass hn hm lam (i * n + j * m)) = _ at hs
    rw [quotToSuperVec_mk] at hs
    have hdeg : (lam.card : ℤ) + i * (n : ℤ) + j * (m : ℤ) = k * ((m : ℤ) * (n : ℤ)) := by
      have hsum_eq := congrArg superVecSum hs
      rw [superVecSum_add_const, superVecSum_rotVec, superVecSum_add_const] at hsum_eq
      have hdiff := superVecSum_partToSuperVec_sub_baseLambda0 lam
      have hpos_nm : (0 : ℤ) < (n : ℤ) + (m : ℤ) := by positivity
      have hmul : ((n : ℤ) + (m : ℤ)) * ((lam.card : ℤ) + i * (n : ℤ) + j * (m : ℤ)) =
          ((n : ℤ) + (m : ℤ)) * (k * ((m : ℤ) * (n : ℤ))) := by
        linarith
      exact mul_left_cancel₀ (ne_of_gt hpos_nm) hmul
    have hy_card : (zeroEntrySet (partToSuperVec lam)).card = 1 := by
      have hset : zeroEntrySet (partToSuperVec lam) =
          (zeroEntrySet (baseLambda0 n m)).image
            (fun p ↦ ((rotRoot hn hm i j (IsoRoot.pos p.1 p.2)).row,
              (rotRoot hn hm i j (IsoRoot.pos p.1 p.2)).col)) := by
        ext ⟨r₀, c₀⟩
        simp only [zeroEntrySet_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        rw [← partToSuperVec_empty n m]
        constructor
        · intro hmem
          have hmem' : rotVec hn hm (-i) (-j) (partToSuperVec lam) +
              constSuperVec (i * (n : ℤ) + j * (m : ℤ)) ∈
              svHyperplane n m (rotRoot hn hm (-i) (-j) (IsoRoot.pos r₀ c₀)) := by
            rw [svHyperplane_add_const, rotVec_mem_svHyperplane_iff, hrot_cancel]
            exact hmem
          rw [hs, svHyperplane_add_const, ← partToSuperVec_empty n m] at hmem'
          let r₁ := rotRoot hn hm (-i) (-j) (IsoRoot.pos r₀ c₀)
          have hr₁_pos : r₁.isPos = true :=
            (rotRoot_isPos hn hm (-i) (-j) (IsoRoot.pos r₀ c₀)).trans
              (by simp [IsoRoot.pos_def])
          have hr₁_eq : IsoRoot.pos r₁.row r₁.col = r₁ := by
            rcases r₁ with ⟨b, row, col⟩
            dsimp only at hr₁_pos
            subst hr₁_pos
            exact IsoRoot.pos_def row col
          refine ⟨(r₁.row, r₁.col), ?_, ?_⟩
          · rw [hr₁_eq]; exact hmem'
          · have hinv : rotRoot hn hm i j (IsoRoot.pos r₁.row r₁.col) = IsoRoot.pos r₀ c₀ := by
              rw [hr₁_eq]
              exact hrot_cancel i j (IsoRoot.pos r₀ c₀)
            exact Prod.ext
              (by simpa [IsoRoot.pos_def] using congrArg IsoRoot.row hinv)
              (by simpa [IsoRoot.pos_def] using congrArg IsoRoot.col hinv)
        · rintro ⟨⟨r₁, c₁⟩, hmem1, hrc⟩
          rw [partToSuperVec_empty] at hmem1
          have hmem2 : baseLambda0 n m + constSuperVec (k * ((m : ℤ) * (n : ℤ))) ∈
              svHyperplane n m (IsoRoot.pos r₁ c₁) :=
            (svHyperplane_add_const _ _ _).mpr hmem1
          rw [← hs, svHyperplane_add_const, rotVec_mem_svHyperplane_iff] at hmem2
          have heq_root : rotRoot hn hm i j (IsoRoot.pos r₁ c₁) = IsoRoot.pos r₀ c₀ := by
            have hr₁_pos : (rotRoot hn hm i j (IsoRoot.pos r₁ c₁)).isPos = true :=
              (rotRoot_isPos hn hm i j (IsoRoot.pos r₁ c₁)).trans (by simp [IsoRoot.pos_def])
            have hr₁_eq : IsoRoot.pos (rotRoot hn hm i j (IsoRoot.pos r₁ c₁)).row
                (rotRoot hn hm i j (IsoRoot.pos r₁ c₁)).col =
                rotRoot hn hm i j (IsoRoot.pos r₁ c₁) := by
              rcases hrr : rotRoot hn hm i j (IsoRoot.pos r₁ c₁) with ⟨b, row, col⟩
              rw [hrr] at hr₁_pos
              dsimp only at hr₁_pos
              subst hr₁_pos
              exact IsoRoot.pos_def row col
            have hrc1 : (rotRoot hn hm i j (IsoRoot.pos r₁ c₁)).row = r₀ :=
              (Prod.mk.inj hrc).1
            have hrc2 : (rotRoot hn hm i j (IsoRoot.pos r₁ c₁)).col = c₀ :=
              (Prod.mk.inj hrc).2
            rw [← hr₁_eq, hrc1, hrc2]
          rw [heq_root] at hmem2
          exact hmem2
      rw [hset, Finset.card_image_of_injective]
      · have h0 := (zeroEntrySet_singleton_iff hn hm hcop (RectPartition.empty n m)).mpr
          (Or.inl ⟨0, hn, fun q ↦ by simp [RectPartition.empty_def]⟩)
        simpa [partToSuperVec_empty] using h0
      · rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
        have hpos1 := rotRoot_isPos hn hm i j (IsoRoot.pos r₁ c₁)
        have hpos2 := rotRoot_isPos hn hm i j (IsoRoot.pos r₂ c₂)
        have hrow : (rotRoot hn hm i j (IsoRoot.pos r₁ c₁)).row =
            (rotRoot hn hm i j (IsoRoot.pos r₂ c₂)).row :=
          (Prod.mk.inj h).1
        have hcol : (rotRoot hn hm i j (IsoRoot.pos r₁ c₁)).col =
            (rotRoot hn hm i j (IsoRoot.pos r₂ c₂)).col :=
          (Prod.mk.inj h).2
        have heq_r : rotRoot hn hm i j (IsoRoot.pos r₁ c₁) =
            rotRoot hn hm i j (IsoRoot.pos r₂ c₂) := by
          ext
          · rw [hpos1, hpos2]
            simp [IsoRoot.pos_def]
          · exact congrArg Fin.val hrow
          · exact congrArg Fin.val hcol
        simp only [rotRoot_def] at heq_r
        have hinj : IsoRoot.pos r₁ c₁ = IsoRoot.pos r₂ c₂ :=
          (nuRootPerm (m := m) hn ^ j).injective ((etaRootPerm (n := n) hm ^ i).injective heq_r)
        exact Prod.ext
          (by simpa [IsoRoot.pos_def] using congrArg IsoRoot.row hinj)
          (by simpa [IsoRoot.pos_def] using congrArg IsoRoot.col hinj)
    have hreduce_rows : ∀ (r : ℕ) (hr : r ≤ n) (nu : RectPartition n m),
        (∀ q : Fin n, nu.parts q = if q.1 < r then m else 0) →
        ∀ t : ℤ, mkPartIntClass hn hm nu t =
          mkPartIntClass hn hm (RectPartition.empty n m) (t + (r : ℤ) * (m : ℤ)) := by
      intro r
      induction r with
      | zero =>
        intro _ nu hnu t
        have hemp : nu = RectPartition.empty n m := by ext q; rw [hnu q]; rfl
        subst hemp; simp
      | succ r ih =>
        intro hr nu hnu t
        have hfull' : nu.IsRowFull hn := by
          simp only [RectPartition.IsRowFull_def]; rw [hnu ⟨0, hn⟩]; simp
        have hrel' : mkPartIntClass hn hm nu t = mkPartIntClass hn hm nu.rowDel (t + m) :=
          Quot.sound (partIntRel_rowDel hn hm hfull' t)
        have hdel' : ∀ q : Fin n, nu.rowDel.parts q = if q.1 < r then m else 0 := by
          intro q; rw [RectPartition.rowDel_parts]
          split_ifs with hq hqr hqr
          · rw [hnu ⟨q.1 + 1, hq⟩]; simp [show q.1 + 1 < r + 1 by omega]
          · rw [hnu ⟨q.1 + 1, hq⟩]; simp [show ¬ q.1 + 1 < r + 1 by omega]
          · have hq1 := q.2; omega
          · rfl
        rw [hrel', ih (by omega) nu.rowDel hdel' (t + m)]
        congr 1; push_cast; ring
    have hreduce_cols : ∀ (s : ℕ) (hs_le : s ≤ m) (nu : RectPartition n m),
        (∀ q : Fin n, nu.parts q = s) →
        ∀ t : ℤ, mkPartIntClass hn hm nu t =
          mkPartIntClass hn hm (RectPartition.empty n m) (t + (s : ℤ) * (n : ℤ)) := by
      intro s
      induction s with
      | zero =>
        intro _ nu hnu t
        have hemp : nu = RectPartition.empty n m := by ext q; rw [hnu q]; rfl
        subst hemp; simp
      | succ s ih =>
        intro hs_le nu hnu t
        have hfull' : nu.IsColFull hm := by
          rw [RectPartition.isColFull_iff_last_pos hn hm, hnu]; omega
        have hrel' : mkPartIntClass hn hm nu t = mkPartIntClass hn hm nu.colDel (t + n) :=
          Quot.sound (partIntRel_colDel hn hm hfull' t)
        have hdel' : ∀ q : Fin n, nu.colDel.parts q = s := by
          intro q; rw [RectPartition.colDel_parts, hnu q]; omega
        rw [hrel', ih (by omega) nu.colDel hdel' (t + n)]
        congr 1; push_cast; ring
    change mkPartIntClass hn hm lam (i * n + j * m) = _
    rcases (zeroEntrySet_singleton_iff hn hm hcop lam).mp hy_card with
      ⟨r, hr, hparts⟩ | ⟨s, hs0, hsm, hparts⟩ | rfl
    · have hcard_r : (lam.card : ℤ) = (r : ℤ) * (m : ℤ) := by
        have hsum : lam.card = r * m := by
          simp only [RectPartition.card_def]
          simp only [hparts]
          calc
            ∑ q : Fin n, (if q.1 < r then m else 0)
              = ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ q.1 < r), m := by
                  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            _ = (Finset.univ.filter (fun q : Fin n ↦ q.1 < r)).card * m := by simp
            _ = r * m := by
                  congr 1
                  calc
                    (Finset.univ.filter (fun q : Fin n ↦ q.1 < r)).card
                      = (Finset.range r).card := by
                          refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
                          · intro q hq
                            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                            exact Finset.mem_range.mpr hq
                          · intro _ _ _ _ h; exact Fin.ext h
                          · intro a ha; rw [Finset.mem_range] at ha
                            exact ⟨⟨a, lt_trans ha hr⟩,
                              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
                    _ = r := Finset.card_range r
        exact_mod_cast hsum
      rw [hreduce_rows r (le_of_lt hr) lam hparts (i * n + j * m)]
      congr 1
      linarith
    · have hcard_s : (lam.card : ℤ) = (s : ℤ) * (n : ℤ) := by
        have hsum : lam.card = s * n := by
          simp only [RectPartition.card_def]
          simp only [hparts, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
        exact_mod_cast hsum
      rw [hreduce_cols s (le_of_lt hsm) lam hparts (i * n + j * m)]
      congr 1
      linarith
    · rw [hreduce_rows n (le_refl n) (RectPartition.full n m)
        (fun q ↦ by simp [RectPartition.full_def, q.2]) (i * n + j * m)]
      congr 1
      have hcard_f : ((RectPartition.full n m).card : ℤ) = (n : ℤ) * (m : ℤ) := by
        simp [RectPartition.card_full]
      linarith

/-- Injectivity propagation along negative steps: for $0 < n$, $0 < m$, $\gcd(n, m) = 1$, and
$s \in \mathcal{X}_{-r}$, if $\hat{x}$ is injective at $s$ (unique preimage at $\hat{x}(s)$),
then $\hat{x}$ is injective at $T_{-r}(s)$. -/
theorem quotToSuperVec_injective_step {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {r : IsoRoot n m} {s : PartIntQuot n m hn hm}
    (hs : s ∈ equivClassDomain hn hm r.negate)
    (hinj_s : ∀ s' : PartIntQuot n m hn hm,
      quotToSuperVec hn hm hcop s' = quotToSuperVec hn hm hcop s → s' = s) :
    let u := equivClassStep hn hm r.negate s
    ∀ u' : PartIntQuot n m hn hm,
      quotToSuperVec hn hm hcop u' = quotToSuperVec hn hm hcop u → u' = u := by
  intro u u' hu'
  have hu_dom : u ∈ equivClassDomain hn hm r := by
    simpa [IsoRoot.negate_negate] using equivClassStep_mem hn hm hcop hs
  obtain ⟨hu_hyp, hu_step⟩ := quotToSuperVec_equivClassStep hn hm hcop hs
  have hu'_hyp : quotToSuperVec hn hm hcop u' ∈ svHyperplane n m r := by
    rw [hu']
    have hmap := (((svAction n m).map (⟨true, rfl⟩ : r.negate ⟶ r.negate.negate)).toEquiv
      ⟨quotToSuperVec hn hm hcop s, hu_hyp⟩).2
    have hstep_mem : svStep r.negate (quotToSuperVec hn hm hcop s) ∈
        svHyperplane n m r.negate.negate := hmap
    dsimp only [u]
    rw [← hu_step, IsoRoot.negate_negate] at hstep_mem
    exact hstep_mem
  have hu'_dom : u' ∈ equivClassDomain hn hm r := by
    induction u' using Quot.ind with
    | mk p =>
      rcases p with ⟨lam', d'⟩
      obtain ⟨i', j', rfl⟩ := bezout_decompose hcop d'
      exact (quotToSuperVec_mem_equivClassDomain_iff hn hm hcop lam' i' j' r).mpr hu'_hyp
  let s' := equivClassStep hn hm r u'
  have hs'_eq : quotToSuperVec hn hm hcop s' = quotToSuperVec hn hm hcop s := by
    dsimp only [s']
    rw [(quotToSuperVec_equivClassStep hn hm hcop hu'_dom).2, hu', hu_step]
    simpa [IsoRoot.negate_negate] using
      svStep_negate_self (r := r.negate) (lam := quotToSuperVec hn hm hcop s)
  have hs'_s : s' = s := hinj_s s' hs'_eq
  have hback : equivClassStep hn hm r.negate s' = u' := by
    dsimp only [s']
    exact equivClassStep_negate_self hn hm hcop hu'_dom
  rw [← hback, hs'_s]

/-- When $0 < n$, $0 < m$, and $\gcd(n, m) = 1$, the map
$\hat{x} : [X \times \mathbb{Z}] \to \mathbb{Z}^{n|m}$ is injective. -/
theorem quotToSuperVec_injective {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) :
    Function.Injective (quotToSuperVec hn hm hcop) := by
  suffices huniq : ∀ u : PartIntQuot n m hn hm,
      ∀ u' : PartIntQuot n m hn hm,
        quotToSuperVec hn hm hcop u' = quotToSuperVec hn hm hcop u → u' = u from
    fun u₁ u₂ h ↦ huniq u₂ u₁ h
  intro u
  have hex : ∃ (lam : RectPartition n m) (i j : ℤ),
      u = mkPartIntClass hn hm lam (i * n + j * m) := by
    induction u using Quot.ind with
    | mk p =>
      rcases p with ⟨lam, d⟩
      obtain ⟨i, j, rfl⟩ := bezout_decompose hcop d
      exact ⟨lam, i, j, rfl⟩
  rcases hex with ⟨lam, i, j, rfl⟩
  obtain ⟨K, hle⟩ := equivClassLe_archimedean hn hm hcop lam i j
  generalize hsrc : mkPartIntClass hn hm lam (i * n + j * m) = s₀ at hle
  clear hsrc
  induction hle using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro u' hu'
    have hk0 : K * ((m : ℤ) * (n : ℤ)) = (K * (m : ℤ)) * (n : ℤ) + 0 * (m : ℤ) := by ring
    rw [hk0, quotToSuperVec_mk] at hu'
    have hrot0 : rotVec hn hm (-(K * (m : ℤ))) (-0)
        (partToSuperVec (RectPartition.empty n m)) = baseLambda0 n m := by
      simp only [rotVec_def]
      rw [neg_zero, zpow_zero, Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq,
        partToSuperVec_empty, ← neg_mul, etaVecPerm_pow_mul_m hm]
    rw [hrot0, ← hk0] at hu'
    exact quotToSuperVec_unique_of_baseLambda0_shift hn hm hcop K u' hu'
  | @head s₁ a hstep _ ih =>
    rcases hstep with ⟨r, hs₁_dom, _, ha_eq⟩
    rw [equivClassAction_map_apply, rhoMor_val] at ha_eq
    simp only [↓reduceIte] at ha_eq
    subst ha_eq
    have hstep_dom : equivClassStep hn hm r s₁ ∈ equivClassDomain hn hm r.negate :=
      equivClassStep_mem hn hm hcop hs₁_dom
    have hinj := quotToSuperVec_injective_step hn hm hcop hstep_dom ih
    simpa [equivClassStep_negate_self hn hm hcop hs₁_dom] using hinj

/-- When $0 < n$, $0 < m$, and $\gcd(n, m) = 1$, the image of
$\hat{x} : [X \times \mathbb{Z}] \to \mathbb{Z}^{n|m}$ equals the Sergeev-Veselov orbit
$\mathbf{O}$. -/
theorem quotToSuperVec_range_eq_svOrbit {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) :
    Set.range (quotToSuperVec hn hm hcop) = svOrbit n m := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    have hex : ∃ (lam : RectPartition n m) (i j : ℤ),
        u = mkPartIntClass hn hm lam (i * n + j * m) := by
      induction u using Quot.ind with
      | mk p =>
        rcases p with ⟨lam, d⟩
        obtain ⟨i, j, rfl⟩ := bezout_decompose hcop d
        exact ⟨lam, i, j, rfl⟩
    rcases hex with ⟨lam, i, j, rfl⟩
    obtain ⟨K, hle⟩ := equivClassLe_archimedean hn hm hcop lam i j
    generalize hsrc : mkPartIntClass hn hm lam (i * n + j * m) = s₀ at hle
    clear hsrc
    induction hle using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have hk0 : K * ((m : ℤ) * (n : ℤ)) = (K * (m : ℤ)) * (n : ℤ) + 0 * (m : ℤ) := by ring
      rw [hk0, quotToSuperVec_mk]
      have hrot0 : rotVec hn hm (-(K * (m : ℤ))) (-0)
          (partToSuperVec (RectPartition.empty n m)) = baseLambda0 n m := by
        simp only [rotVec_def]
        rw [neg_zero, zpow_zero, Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq,
          partToSuperVec_empty, ← neg_mul, etaVecPerm_pow_mul_m hm]
      rw [hrot0, ← hk0]
      exact baseLambda0_add_mul_mn_mem_svOrbit n m K
    | @head s₀ a hstep _ ih =>
      rcases hstep with ⟨r, hs₀_dom, _, ha_eq⟩
      rw [equivClassAction_map_apply, rhoMor_val] at ha_eq
      simp only [↓reduceIte] at ha_eq
      subst ha_eq
      obtain ⟨hs₀_hyp, hs₀_eq⟩ := quotToSuperVec_equivClassStep hn hm hcop hs₀_dom
      rw [hs₀_eq] at ih
      have hstep_mem : svStep r (quotToSuperVec hn hm hcop s₀) ∈ svHyperplane n m r.negate :=
        svStep_mem hs₀_hyp
      have hback : svStep r.negate (svStep r (quotToSuperVec hn hm hcop s₀)) =
          quotToSuperVec hn hm hcop s₀ :=
        svStep_negate_self
      have hadj : OrbitRel (svAction n m)
          (svStep r (quotToSuperVec hn hm hcop s₀)) (quotToSuperVec hn hm hcop s₀) := by
        rw [orbitRel_def]
        exact Relation.ReflTransGen.single ((cayleyDigraph_adj _ _ _).mpr
          ⟨r.negate, r.negate.negate, ⟨true, rfl⟩, hstep_mem,
            by rw [svAction_map_true_val]; exact hback⟩)
      change _ ∈ orbitSet (svAction n m) (baseLambda0 n m) at ih
      change _ ∈ orbitSet (svAction n m) (baseLambda0 n m)
      rw [mem_orbitSet_iff] at ih ⊢
      exact orbitRel_trans (svAction n m) ih hadj
  · intro hv
    change v ∈ orbitSet (svAction n m) (baseLambda0 n m) at hv
    rw [mem_orbitSet_iff, orbitRel_def] at hv
    induction hv with
    | refl =>
      refine ⟨mkPartIntClass hn hm (RectPartition.empty n m) 0, ?_⟩
      have h0 : (0 : ℤ) = 0 * (n : ℤ) + 0 * (m : ℤ) := by ring
      rw [h0, quotToSuperVec_mk]
      ext idx <;> simp [rotVec_def, constSuperVec_def]
    | @tail u w _ hadj ih =>
      rcases ih with ⟨s, rfl⟩
      rw [cayleyDigraph_adj] at hadj
      rcases hadj with ⟨r, s_root, f, ha_mem, huv⟩
      rw [svAction_map_apply] at huv
      rcases f with ⟨isPos, rfl⟩
      cases isPos
      · simp only [Bool.false_eq_true, ↓reduceIte] at huv
        exact ⟨s, huv⟩
      · simp only [↓reduceIte] at huv
        have hs_dom : s ∈ equivClassDomain hn hm r := by
          induction s using Quot.ind with
          | mk p =>
            rcases p with ⟨lam, d⟩
            obtain ⟨i, j, rfl⟩ := bezout_decompose hcop d
            exact (quotToSuperVec_mem_equivClassDomain_iff hn hm hcop lam i j r).mpr ha_mem
        refine ⟨equivClassStep hn hm r s, ?_⟩
        rw [(quotToSuperVec_equivClassStep hn hm hcop hs_dom).2]
        exact huv

/-- When $0 < n$, $0 < m$, and $\gcd(n, m) = 1$, the canonical bijection
$\hat{x} : [X \times \mathbb{Z}] \simeq \mathbf{O}$ onto the Sergeev-Veselov orbit. -/
noncomputable def hatXEquiv {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) : PartIntQuot n m hn hm ≃ ↥(svOrbit n m) :=
  (Equiv.ofInjective (quotToSuperVec hn hm hcop) (quotToSuperVec_injective hn hm hcop)).trans
    (Equiv.subtypeEquivRight (fun v ↦ by rw [quotToSuperVec_range_eq_svOrbit hn hm hcop]))

@[simp]
theorem hatXEquiv_val {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (q : PartIntQuot n m hn hm) :
    (hatXEquiv hn hm hcop q).1 = quotToSuperVec hn hm hcop q := rfl

/-- Basepoint preservation under $\hat{x}$: $\hat{x}([\emptyset, 0]) = \Lambda_0$. -/
theorem hatXEquiv_empty_zero {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) :
    (hatXEquiv hn hm hcop (mkPartIntClass hn hm (RectPartition.empty n m) 0)).1 =
      baseLambda0 n m := by
  have h0 : (0 : ℤ) = 0 * (n : ℤ) + 0 * (m : ℤ) := by ring
  rw [hatXEquiv_val, h0, quotToSuperVec_mk]
  ext idx <;> simp [rotVec_def, constSuperVec_def]

/-- When $0 < n$, $0 < m$, and $\gcd(n, m) = 1$, the map
$\hat{x} : [X \times \mathbb{Z}] \simeq \mathbf{O}$ is a
$\mathfrak{T}_{\mathrm{iso}}$-equivariant bijection between the groupoid action $\mathbb{F}$
(`equivClassAction`) and the restricted Sergeev-Veselov action $SV|_{\mathbf{O}}$
(`(svAction n m).restrictOrbit (baseLambda0 n m)`). -/
theorem mainTheorem_equivariantBijection {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) :
    IsEquivariantBijection
      (equivClassAction hn hm hcop)
      ((svAction n m).restrictOrbit (baseLambda0 n m))
      (hatXEquiv hn hm hcop) where
  map_obj r := by
    ext ⟨v, hv⟩
    simp only [Set.mem_image, SymmGroupoidAction.restrictOrbit_obj, equivClassAction_obj,
      Set.mem_ofPred_eq]
    change (∃ x ∈ equivClassDomain hn hm r, hatXEquiv hn hm hcop x = ⟨v, hv⟩) ↔
      v ∈ svHyperplane n m r
    constructor
    · rintro ⟨s, hs_dom, hs_eq⟩
      have hv_eq : quotToSuperVec hn hm hcop s = v := congrArg Subtype.val hs_eq
      rw [← hv_eq]
      induction s using Quot.ind with
      | mk p =>
        rcases p with ⟨lam, d⟩
        obtain ⟨i, j, rfl⟩ := bezout_decompose hcop d
        exact (quotToSuperVec_mem_equivClassDomain_iff hn hm hcop lam i j r).mp hs_dom
    · intro hv_hyp
      have hv' : v ∈ Set.range (quotToSuperVec hn hm hcop) :=
        (quotToSuperVec_range_eq_svOrbit hn hm hcop).symm ▸ hv
      rcases hv' with ⟨s, hs_eq⟩
      refine ⟨s, ?_, Subtype.ext hs_eq⟩
      induction s using Quot.ind with
      | mk p =>
        rcases p with ⟨lam, d⟩
        obtain ⟨i, j, rfl⟩ := bezout_decompose hcop d
        rw [← hs_eq] at hv_hyp
        exact (quotToSuperVec_mem_equivClassDomain_iff hn hm hcop lam i j r).mpr hv_hyp
  map_mor {r s} f x hx := by
    apply Subtype.ext
    have hx_mem : (hatXEquiv hn hm hcop x).1 ∈ ((svAction n m).obj r).carrier :=
      (quotToSuperVec_equivClassStep hn hm hcop hx).1
    have hL : (hatXEquiv hn hm hcop
        (symmHomApply ((equivClassAction hn hm hcop).map f) ⟨x, hx⟩).1).1 =
        if f.1 then svStep r (quotToSuperVec hn hm hcop x) else quotToSuperVec hn hm hcop x := by
      rw [hatXEquiv_val, equivClassAction_map_apply]
      rcases f with ⟨b, rfl⟩
      cases b
      · simp
      · simp [(quotToSuperVec_equivClassStep hn hm hcop hx).2]
    have hR := SymmGroupoidAction.restrictOrbit_map_apply (svAction n m) (baseLambda0 n m) f
      ⟨(hatXEquiv hn hm hcop x : ↥(orbitSet (svAction n m) (baseLambda0 n m))),
        by rw [SymmGroupoidAction.restrictOrbit_obj]; exact hx_mem⟩ hx_mem
    rw [svAction_map_apply] at hR
    have hval : (hatXEquiv hn hm hcop x).1 = quotToSuperVec hn hm hcop x :=
      hatXEquiv_val hn hm hcop x
    rw [hval] at hR
    exact hL.trans hR.symm

/-- When $0 < n$, $0 < m$, and $\gcd(n, m) = 1$, the Cayley digraph of $\mathbb{F}$ on
$[X \times \mathbb{Z}]$ is isomorphic to the Cayley digraph of $SV$ on the orbit $\mathbf{O}$.
-/
noncomputable def mainTheorem_cayleyDigraphIso {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) :
    Digraph.Iso
      (cayleyDigraph (equivClassAction hn hm hcop))
      (cayleyDigraph ((svAction n m).restrictOrbit (baseLambda0 n m))) :=
  (mainTheorem_equivariantBijection hn hm hcop).toDigraphIso

/-- Transitivity of the restricted Sergeev-Veselov action $SV|_{\mathbf{O}}$ on $\mathbf{O}$. -/
theorem isTransitiveAction_svOrbit (n m : ℕ) :
    IsTransitiveAction ((svAction n m).restrictOrbit (baseLambda0 n m)) :=
  isTransitiveAction_restrictOrbit (svAction n m) (baseLambda0 n m)

/-- When $0 < n$, $0 < m$, and $\gcd(n, m) = 1$, the groupoid action $\mathbb{F}$ on
$[X \times \mathbb{Z}]$ is transitive. -/
theorem isTransitiveAction_equivClassAction {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) :
    IsTransitiveAction (equivClassAction hn hm hcop) :=
  (mainTheorem_equivariantBijection hn hm hcop).isTransitiveAction_iff.mpr
    (isTransitiveAction_svOrbit n m)

end BijectivityAndMainTheorem

end Papers.arxiv_2412_16259
