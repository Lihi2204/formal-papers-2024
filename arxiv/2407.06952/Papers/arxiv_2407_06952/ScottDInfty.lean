module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "Domain theory in univalent
   foundations I: Directed complete posets and Scott's $D_\infty$", arXiv:2407.06952 (v1),
   https://arxiv.org/abs/2407.06952v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06952.Lifting
public import Papers.arxiv_2407_06952.Bilimits

/-!
# Scott's $D_\infty$ Model of the Untyped $\lambda$-Calculus

Formalizes Section 8 (`sec:Scott-D-infty`) of Tom de Jong,
*Domain theory in univalent foundations I: Directed complete posets and Scott's $D_\infty$*
(`arXiv:2407.06952v1`).

## Main declarations

- `Papers.arxiv_2407_06952.ScottDInfty.scottD`:
  the inductive sequence of pointed $\mathcal{U}_0$-dcpos $D_n : \mathrm{DCPO}_{0,1,1}$ starting
  at $D_0 = \mathcal{L}_{\mathcal{U}_0}(\mathbf{1}_{\mathcal{U}_0})$ with $D_{n+1} = D_n^{D_n}$.
- `Papers.arxiv_2407_06952.ScottDInfty.scottStepEP`,
  `Papers.arxiv_2407_06952.ScottDInfty.scottEmb`,
  `Papers.arxiv_2407_06952.ScottDInfty.scottProj`:
  the step embedding-projection pairs $(\varepsilon_n, \pi_n)$ between $D_n$ and $D_{n+1}$.
- `Papers.arxiv_2407_06952.ScottDInfty.scottEP`,
  `Papers.arxiv_2407_06952.ScottDInfty.scottEmbLe`,
  `Papers.arxiv_2407_06952.ScottDInfty.scottProjLe`:
  composite embedding-projection pairs $(\varepsilon_{n,m}, \pi_{n,m})$ for $n \le m$, with
  identity, successor, and transitivity laws.
- `Papers.arxiv_2407_06952.ScottDInfty.natPreorderU`,
  `Papers.arxiv_2407_06952.ScottDInfty.epDiagram`,
  `Papers.arxiv_2407_06952.ScottDInfty.dInfty`,
  `Papers.arxiv_2407_06952.ScottDInfty.embInfty`,
  `Papers.arxiv_2407_06952.ScottDInfty.projInfty`,
  `Papers.arxiv_2407_06952.ScottDInfty.epInfty`,
  `Papers.arxiv_2407_06952.ScottDInfty.pointedDInfty`:
  Scott's $D_\infty$ as the bilimit of the sequential diagram, its limit projections
  $\pi_{n,\infty}$, colimit embeddings $\varepsilon_{n,\infty}$, and pointed dcpo structure.
- `Papers.arxiv_2407_06952.ScottDInfty.scottProj_strict`,
  `Papers.arxiv_2407_06952.ScottDInfty.scottProjLe_strict`:
  strictness of the projections $\pi_n$ and $\pi_{n,m}$.
- `Papers.arxiv_2407_06952.ScottDInfty.phiStep`,
  `Papers.arxiv_2407_06952.ScottDInfty.phi`,
  `Papers.arxiv_2407_06952.ScottDInfty.phi_eq_sup`,
  `Papers.arxiv_2407_06952.ScottDInfty.psiStep`,
  `Papers.arxiv_2407_06952.ScottDInfty.psi`,
  `Papers.arxiv_2407_06952.ScottDInfty.psi_eq_sup`,
  `Papers.arxiv_2407_06952.ScottDInfty.psi_phi`,
  `Papers.arxiv_2407_06952.ScottDInfty.phi_psi`,
  `Papers.arxiv_2407_06952.ScottDInfty.dInftyIsoSelfExp`:
  the mutually inverse Scott continuous maps $\Phi : D_\infty \to D_\infty^{D_\infty}$ and
  $\Psi : D_\infty^{D_\infty} \to D_\infty$, establishing $D_\infty \cong D_\infty^{D_\infty}$.
- `Papers.arxiv_2407_06952.ScottDInfty.embInfty_zero_eta_ne_bot`,
  `Papers.arxiv_2407_06952.ScottDInfty.instNontrivialDInfty`,
  `Papers.arxiv_2407_06952.ScottDInfty.dInfty_isLocallySmall`:
  nontriviality and local smallness of $D_\infty$.

## Source correspondence

- `part-1.tex`, Section 8:
  - Definition 8.1: `scottD`
  - Definition 8.2 & Lemma 8.3: `scottStepEP`, `scottEmb`, `scottProj`
  - Definition 8.4: `scottEP`, `scottEP_self`, `scottEP_succ`, `scottEP_trans`, `scottEmbLe`,
    `scottProjLe`
  - Definition 8.5: `natPreorderU`, `epDiagram`, `dInfty`, `embInfty`, `projInfty`, `epInfty`
  - Lemma 8.6: `scottProj_strict`, `scottProjLe_strict`
  - Proposition 8.7: `pointedDInfty`
  - Definition 8.8 & Lemma 8.9: `phiStep`,
    `phiStep_succ`, `phiStep_comp_embLe`
  - Definition 8.10 & Lemma 8.11: `phi`, `phi_eq_sup`
  - Definition 8.12 & Lemma 8.13: `psiStep`,
    `proj_comp_psiStep_succ`, `projLe_comp_psiStep`
  - Definition 8.14 & Lemma 8.15: `psi`, `psi_eq_sup`
  - Theorem 8.16: `psi_phi`, `phi_psi`,
    `dInftyIsoSelfExp`
  - Remark 8.17: `embInfty_zero_eta_ne_bot`, `instNontrivialDInfty`, `dInfty_isLocallySmall`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_06952

namespace ScottDInfty

universe u t

/-! ### Private $\omega$-Chain Suprema Helpers -/

private theorem sup_eq_chainSup {D : DCPO.{0, u, t}} (x : ℕ → D) (hdir : IsDirected x)
    (hx : IsChain x) :
    D.sup x hdir = D.chainSup x hx := by
  apply le_antisymm
  · exact D.sup_le x hdir _ fun n ↦ D.le_chainSup x hx n
  · exact D.chainSup_le x hx _ fun n ↦ D.le_sup x hdir n

private theorem chainSup_congr {D : DCPO.{0, u, t}} {x y : ℕ → D}
    (hx : IsChain x) (hy : IsChain y) (h : ∀ n, x n = y n) :
    D.chainSup x hx = D.chainSup y hy := by
  apply le_antisymm
  · exact D.chainSup_le x hx _ fun n ↦ h n ▸ D.le_chainSup y hy n
  · exact D.chainSup_le y hy _ fun n ↦ (h n).symm ▸ D.le_chainSup x hx n

private theorem chainSup_shift {D : DCPO.{0, u, t}} (x : ℕ → D) (hx : IsChain x) :
    D.chainSup (fun n ↦ x (n + 1)) (fun n ↦ hx (n + 1)) = D.chainSup x hx := by
  apply le_antisymm
  · exact D.chainSup_le _ _ _ fun n ↦ D.le_chainSup x hx (n + 1)
  · exact D.chainSup_le x hx _ fun n ↦
      le_trans (hx n) (D.le_chainSup (fun m ↦ x (m + 1)) (fun m ↦ hx (m + 1)) n)

private theorem isChain_diag {D : DCPO.{0, u, t}} (a : ℕ → ℕ → D)
    (hrow : ∀ n, IsChain (fun m ↦ a n m)) (hcol : ∀ m, IsChain (fun n ↦ a n m)) :
    IsChain (fun n ↦ a n n) :=
  fun n ↦ le_trans (hcol n n) (hrow (n + 1) n)

private theorem isChain_rowSup {D : DCPO.{0, u, t}} (a : ℕ → ℕ → D)
    (hrow : ∀ n, IsChain (fun m ↦ a n m)) (hcol : ∀ m, IsChain (fun n ↦ a n m)) :
    IsChain (fun n ↦ D.chainSup (fun m ↦ a n m) (hrow n)) :=
  fun n ↦ D.chainSup_mono (hrow n) (hrow (n + 1)) fun m ↦ hcol m n

private theorem chainSup_diag {D : DCPO.{0, u, t}} (a : ℕ → ℕ → D)
    (hrow : ∀ n, IsChain (fun m ↦ a n m)) (hcol : ∀ m, IsChain (fun n ↦ a n m)) :
    D.chainSup (fun n ↦ a n n) (isChain_diag a hrow hcol) =
      D.chainSup (fun n ↦ D.chainSup (fun m ↦ a n m) (hrow n))
        (isChain_rowSup a hrow hcol) := by
  apply le_antisymm
  · refine D.chainSup_le _ _ _ fun n ↦ ?_
    exact le_trans (D.le_chainSup (fun m ↦ a n m) (hrow n) n)
      (D.le_chainSup (fun n' ↦ D.chainSup (fun m ↦ a n' m) (hrow n'))
        (isChain_rowSup a hrow hcol) n)
  · refine D.chainSup_le _ _ _ fun n ↦ D.chainSup_le _ _ _ fun m ↦ ?_
    let k := max n m
    have h1 : a n m ≤ a k m := (hcol m).monotone (le_max_left n m)
    have h2 : a k m ≤ a k k := (hrow k).monotone (le_max_right n m)
    exact le_trans (le_trans h1 h2)
      (D.le_chainSup (fun i ↦ a i i) (isChain_diag a hrow hcol) k)

/-! ### The Inductive Sequence $D_n$ and Step Embedding-Projection Pairs -/

/-- Inductively defined sequence of pointed $\mathcal{U}_0$-dcpos $D_n : \mathrm{DCPO}_{0,1,1}$
with $D_0 = \mathcal{L}_{\mathcal{U}_0}(\mathbf{1}_{\mathcal{U}_0})$ and $D_{n+1} = D_n^{D_n}$. -/
@[reducible]
noncomputable def scottD : ℕ → PointedDCPO.{0, 1, 1}
  | 0 => Lifting.pointedDCPO.{0, 0} PUnit.{1}
  | n + 1 => PointedDCPO.exp (scottD n).toDCPO (scottD n)

theorem scottD_zero : scottD 0 = Lifting.pointedDCPO.{0, 0} PUnit.{1} :=
  rfl

theorem scottD_succ (n : ℕ) :
    scottD (n + 1) = PointedDCPO.exp (scottD n).toDCPO (scottD n) :=
  rfl

/-- Base case `(ε₀, π₀)` of the step embedding-projection pairs. -/
noncomputable def scottStepEPZero :
    EPPair (scottD 0).toDCPO (scottD 1).toDCPO where
  emb :=
    { toFun := fun x ↦ DCPOHom.const (scottD 0).toDCPO x
      continuous := fun _ α h ↦ ⟨fun i _ ↦ (scottD 0).toDCPO.le_sup α h i,
        fun g hg _ ↦ (scottD 0).toDCPO.sup_le α h (g _) (fun i ↦ hg i _)⟩ }
  proj := (DCPO.evalHom (scottD 0).toDCPO (scottD 0).toDCPO).comp
    (DCPO.prodMkHom (DCPOHom.id (scottD 1).toDCPO)
      (DCPOHom.const (scottD 1).toDCPO (scottD 0).bot))
  proj_emb _ := rfl
  emb_proj_le f x := f.monotone ((scottD 0).bot_le x)

/-- Inductive step `(ε_{n+1}, π_{n+1})` of the step embedding-projection pairs. -/
noncomputable def scottStepEPSucc (n : ℕ)
    (ih : EPPair (scottD n).toDCPO (scottD (n + 1)).toDCPO) :
    EPPair (scottD (n + 1)).toDCPO (scottD (n + 2)).toDCPO where
  emb := (DCPOHom.postcompHom (scottD (n + 1)).toDCPO ih.emb).comp
    (DCPOHom.precompHom (scottD n).toDCPO ih.proj)
  proj := (DCPOHom.postcompHom (scottD n).toDCPO ih.proj).comp
    (DCPOHom.precompHom (scottD (n + 1)).toDCPO ih.emb)
  proj_emb f := DCPOHom.ext fun x ↦ by
    change ih.proj (ih.emb (f (ih.proj (ih.emb x)))) = f x
    rw [ih.proj_emb, ih.proj_emb]
  emb_proj_le f y := by
    change ih.emb (ih.proj (f (ih.emb (ih.proj y)))) ≤ f y
    exact le_trans
      (ih.emb.monotone (ih.proj.monotone (f.monotone (ih.emb_proj_le y))))
      (ih.emb_proj_le (f y))

/-- Inductively defined embedding-projection pairs $(\varepsilon_n, \pi_n)$ between
$D_n$ and $D_{n+1}$. -/
noncomputable def scottStepEP :
    ∀ n : ℕ, EPPair (scottD n).toDCPO (scottD (n + 1)).toDCPO
  | 0 => scottStepEPZero
  | n + 1 => scottStepEPSucc n (scottStepEP n)

/-- The step embedding $\varepsilon_n : D_n \to D_{n+1}$. -/
noncomputable def scottEmb (n : ℕ) :
    DCPOHom (scottD n).toDCPO (scottD (n + 1)).toDCPO :=
  (scottStepEP n).emb

/-- The step projection $\pi_n : D_{n+1} \to D_n$. -/
noncomputable def scottProj (n : ℕ) :
    DCPOHom (scottD (n + 1)).toDCPO (scottD n).toDCPO :=
  (scottStepEP n).proj

@[simp]
theorem scottEmb_zero_apply (x y : scottD 0) :
    scottEmb 0 x y = x :=
  rfl

theorem scottEmb_zero (x : scottD 0) :
    scottEmb 0 x = DCPOHom.const (scottD 0).toDCPO x :=
  DCPOHom.ext fun _ ↦ rfl

@[simp]
theorem scottProj_zero_apply (f : scottD 1) :
    scottProj 0 f = f (scottD 0).bot :=
  rfl

@[simp]
theorem scottEmb_succ_apply (n : ℕ) (f : scottD (n + 1)) (y : scottD (n + 1)) :
    scottEmb (n + 1) f y = scottEmb n (f (scottProj n y)) :=
  rfl

@[simp]
theorem scottProj_succ_apply (n : ℕ) (f : scottD (n + 2)) (x : scottD n) :
    scottProj (n + 1) f x = scottProj n (f (scottEmb n x)) :=
  rfl

theorem scottEmb_succ (n : ℕ) (f : scottD (n + 1)) :
    scottEmb (n + 1) f = (scottEmb n).comp (f.comp (scottProj n)) :=
  DCPOHom.ext fun _ ↦ rfl

theorem scottProj_succ (n : ℕ) (f : scottD (n + 2)) :
    scottProj (n + 1) f = (scottProj n).comp (f.comp (scottEmb n)) :=
  DCPOHom.ext fun _ ↦ rfl

@[simp]
theorem scottProj_comp_scottEmb (n : ℕ) (x : scottD n) :
    scottProj n (scottEmb n x) = x :=
  (scottStepEP n).proj_emb x

theorem scottEmb_comp_scottProj_le (n : ℕ) (y : scottD (n + 1)) :
    scottEmb n (scottProj n y) ≤ y :=
  (scottStepEP n).emb_proj_le y

/-! ### Composite Embedding-Projection Pairs $(\varepsilon_{n,m}, \pi_{n,m})$ -/

/-- Auxiliary additive composite embedding-projection pair from $D_n$ to $D_{n+k}$. -/
noncomputable def scottEPAdd (n : ℕ) :
    ∀ k : ℕ, EPPair (scottD n).toDCPO (scottD (n + k)).toDCPO
  | 0 => EPPair.id (scottD n).toDCPO
  | k + 1 => (scottStepEP (n + k)).comp (scottEPAdd n k)

/-- Composite embedding-projection pair $(\varepsilon_{n,m}, \pi_{n,m})$ from $D_n$ to $D_m$
whenever $n \le m$. -/
noncomputable def scottEP (n m : ℕ) (h : n ≤ m) :
    EPPair (scottD n).toDCPO (scottD m).toDCPO :=
  Nat.add_sub_of_le h ▸ scottEPAdd n (m - n)

private theorem scottEPCast_congr {n m₁ m₂ k₁ k₂ : ℕ}
    (hk : k₁ = k₂) (h₁ : n + k₁ = m₁) (h₂ : n + k₂ = m₂) (hm : m₁ = m₂) :
    (h₁ ▸ scottEPAdd n k₁) = hm ▸ (h₂ ▸ scottEPAdd n k₂) := by
  subst hk
  subst hm
  rfl

private theorem scottEP_eq_add {n m k : ℕ} (hnm : n ≤ m) (hk : n + k = m) :
    scottEP n m hnm = hk ▸ scottEPAdd n k :=
  scottEPCast_congr (Nat.sub_eq_of_eq_add (Nat.add_comm n k ▸ hk).symm)
    (Nat.add_sub_of_le hnm) hk rfl

/-- When $n = m$, `scottEP n n hnn` equals the identity embedding-projection pair. -/
theorem scottEP_self (n : ℕ) (hnn : n ≤ n) :
    scottEP n n hnn = EPPair.id (scottD n).toDCPO :=
  scottEP_eq_add hnn (Nat.add_zero n)

/-- When $m = n + 1$, `scottEP n (n + 1) hn` equals `scottStepEP n`. -/
theorem scottEP_succ (n : ℕ) (hn : n ≤ n + 1) :
    scottEP n (n + 1) hn = scottStepEP n := by
  rw [scottEP_eq_add (k := 1) hn rfl]
  exact EPPair.comp_id (scottStepEP n)

private theorem scottEP_succ_right {n m : ℕ} (hnm : n ≤ m) (hnm' : n ≤ m + 1) :
    scottEP n (m + 1) hnm' = (scottStepEP m).comp (scottEP n m hnm) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [scottEP_eq_add (k := k) hnm rfl, scottEP_eq_add (k := k + 1) hnm' rfl]
  rfl

/-- Composition law for `scottEP`: for $n \le m \le k$,
`scottEP n k hnk = (scottEP m k hmk).comp (scottEP n m hnm)`. -/
theorem scottEP_trans {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) (hnk : n ≤ k) :
    scottEP n k hnk = (scottEP m k hmk).comp (scottEP n m hnm) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction d with
  | zero =>
    change scottEP n m hnk = (scottEP m m hmk).comp (scottEP n m hnm)
    rw [scottEP_self m hmk, EPPair.id_comp]
  | succ d ih =>
    have hmd : m ≤ m + d := Nat.le_add_right m d
    have hnd : n ≤ m + d := le_trans hnm hmd
    change scottEP n ((m + d) + 1) hnk =
      (scottEP m ((m + d) + 1) hmk).comp (scottEP n m hnm)
    rw [scottEP_succ_right hnd hnk, scottEP_succ_right hmd hmk, ih hmd hnd, EPPair.comp_assoc]

/-- The composite embedding $\varepsilon_{n,m} : D_n \to D_m$ for $n \le m$. -/
noncomputable def scottEmbLe {n m : ℕ} (h : n ≤ m) :
    DCPOHom (scottD n).toDCPO (scottD m).toDCPO :=
  (scottEP n m h).emb

/-- The composite projection $\pi_{n,m} : D_m \to D_n$ for $n \le m$. -/
noncomputable def scottProjLe {n m : ℕ} (h : n ≤ m) :
    DCPOHom (scottD m).toDCPO (scottD n).toDCPO :=
  (scottEP n m h).proj

@[simp]
theorem scottEmbLe_self {n : ℕ} (h : n ≤ n) (x : scottD n) :
    scottEmbLe h x = x :=
  congrArg (fun p ↦ p.emb x) (scottEP_self n h)

@[simp]
theorem scottProjLe_self {n : ℕ} (h : n ≤ n) (x : scottD n) :
    scottProjLe h x = x :=
  congrArg (fun p ↦ p.proj x) (scottEP_self n h)

theorem scottEmbLe_succ {n : ℕ} (h : n ≤ n + 1) :
    scottEmbLe h = scottEmb n :=
  congrArg EPPair.emb (scottEP_succ n h)

theorem scottProjLe_succ {n : ℕ} (h : n ≤ n + 1) :
    scottProjLe h = scottProj n :=
  congrArg EPPair.proj (scottEP_succ n h)

theorem scottEmbLe_trans {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) (hnk : n ≤ k) :
    scottEmbLe hnk = (scottEmbLe hmk).comp (scottEmbLe hnm) :=
  congrArg EPPair.emb (scottEP_trans hnm hmk hnk)

theorem scottProjLe_trans {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) (hnk : n ≤ k) :
    scottProjLe hnk = (scottProjLe hnm).comp (scottProjLe hmk) :=
  congrArg EPPair.proj (scottEP_trans hnm hmk hnk)

private theorem scottEmbLe_succ_right {n m : ℕ} (hnm : n ≤ m) (hnm' : n ≤ m + 1) :
    scottEmbLe hnm' = (scottEmb m).comp (scottEmbLe hnm) := by
  rw [scottEmbLe_trans hnm (Nat.le_succ m) hnm', scottEmbLe_succ]

private theorem scottProjLe_succ_right {n m : ℕ} (hnm : n ≤ m) (hnm' : n ≤ m + 1) :
    scottProjLe hnm' = (scottProjLe hnm).comp (scottProj m) := by
  rw [scottProjLe_trans hnm (Nat.le_succ m) hnm', scottProjLe_succ]

/-! ### Construction of $D_\infty$ -/

/-- The natural numbers `ℕ` with their standard order as a `PreorderU.{0, 0}`. -/
@[reducible]
def natPreorderU : PreorderU.{0, 0} where
  Carrier := ℕ
  le m n := ⟨m ≤ n⟩
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans

/-- The directed diagram of `scottD n` and `scottEP n m` indexed by `natPreorderU`. -/
@[reducible]
noncomputable def epDiagram : DirectedEPDiagram.{0, 0, 1, 1} where
  index := natPreorderU
  nonempty := ⟨0⟩
  semidirected m n := ⟨max m n, Nat.le_max_left m n, Nat.le_max_right m n⟩
  dcpo n := (scottD n).toDCPO
  ep {n m} h := scottEP n m h
  ep_id := scottEP_self
  ep_comp := @scottEP_trans

/-- Scott's $D_\infty$, constructed as the bilimit of `epDiagram`. -/
@[reducible]
noncomputable def dInfty : DCPO.{0, 1, 1} :=
  Bilimit.dcpo epDiagram

/-- The `n`-th colimit embedding $\varepsilon_{n,\infty} : D_n \to D_\infty$. -/
noncomputable def embInfty (n : ℕ) : DCPOHom (scottD n).toDCPO dInfty :=
  Bilimit.embInfty epDiagram n

/-- The `n`-th limit projection $\pi_{n,\infty} : D_\infty \to D_n$. -/
noncomputable def projInfty (n : ℕ) : DCPOHom dInfty (scottD n).toDCPO :=
  Bilimit.projInfty epDiagram n

/-- The embedding-projection pair $(\varepsilon_{n,\infty}, \pi_{n,\infty})$ between $D_n$ and
$D_\infty$. -/
noncomputable def epInfty (n : ℕ) : EPPair (scottD n).toDCPO dInfty :=
  Bilimit.epPairInfty epDiagram n

@[simp]
theorem projInfty_apply (n : ℕ) (σ : dInfty) :
    projInfty n σ = σ n :=
  rfl

theorem projInfty_embInfty (n : ℕ) (x : scottD n) :
    projInfty n (embInfty n x) = x :=
  (epInfty n).proj_emb x

@[simp]
theorem embInfty_self_apply (n : ℕ) (x : scottD n) :
    embInfty n x n = x :=
  (epInfty n).proj_emb x

theorem embInfty_projInfty_le (n : ℕ) (σ : dInfty) :
    embInfty n (projInfty n σ) ≤ σ :=
  (epInfty n).emb_proj_le σ

@[simp]
theorem projLe_comp_projInfty {n m : ℕ} (h : n ≤ m) :
    (scottProjLe h).comp (projInfty m) = projInfty n :=
  Bilimit.proj_comp_projInfty epDiagram h

@[simp]
theorem proj_comp_projInfty (n : ℕ) :
    (scottProj n).comp (projInfty (n + 1)) = projInfty n := by
  rw [← scottProjLe_succ (Nat.le_succ n)]
  exact projLe_comp_projInfty (Nat.le_succ n)

@[simp]
theorem embInfty_comp_embLe {n m : ℕ} (h : n ≤ m) :
    (embInfty m).comp (scottEmbLe h) = embInfty n :=
  Bilimit.embInfty_comp_emb epDiagram h

@[simp]
theorem embInfty_comp_emb (n : ℕ) :
    (embInfty (n + 1)).comp (scottEmb n) = embInfty n := by
  rw [← scottEmbLe_succ (Nat.le_succ n)]
  exact embInfty_comp_embLe (Nat.le_succ n)

/-! ### Strictness of Projections and Pointedness of $D_\infty$ -/

/-- Every step projection $\pi_n : D_{n+1} \to D_n$ is strict. -/
theorem scottProj_strict (n : ℕ) :
    IsStrict (D := scottD (n + 1)) (E := scottD n) (scottProj n) := by
  induction n with
  | zero =>
    change scottProj 0 (scottD 1).bot = (scottD 0).bot
    rfl
  | succ n ih =>
    apply DCPOHom.ext
    intro x
    change scottProj n ((scottD (n + 2)).bot (scottEmb n x)) = (scottD (n + 1)).bot x
    exact ih

/-- Every composite projection $\pi_{n,m} : D_m \to D_n$ ($n \le m$) is strict. -/
theorem scottProjLe_strict {n m : ℕ} (h : n ≤ m) :
    IsStrict (D := scottD m) (E := scottD n) (scottProjLe h) := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp h
    exact scottProjLe_self h _
  | succ m ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact scottProjLe_self h _
    · have h' : n ≤ m := Nat.lt_succ_iff.mp hlt
      change scottProjLe h (scottD (m + 1)).bot = (scottD n).bot
      rw [scottProjLe_succ_right h' h, DCPOHom.comp_apply, scottProj_strict m]
      exact ih h'

/-- Scott's $D_\infty$ as a pointed $\mathcal{U}_0$-dcpo with least element `n ↦ (scottD n).bot`. -/
noncomputable def pointedDInfty : PointedDCPO.{0, 1, 1} where
  toDCPO := dInfty
  bot :=
    { toFun := fun n ↦ (scottD n).bot
      compat := fun _ _ h ↦ scottProjLe_strict h }
  bot_le σ n := (scottD n).bot_le (σ n)

@[simp]
theorem pointedDInfty_bot_toFun (n : ℕ) :
    pointedDInfty.bot.toFun n = (scottD n).bot :=
  rfl

theorem projInfty_pointedDInfty_bot (n : ℕ) :
    projInfty n pointedDInfty.bot = (scottD n).bot :=
  rfl

/-! ### The Map $\Phi : D_\infty \to D_\infty^{D_\infty}$ -/

/-- The cocone components $\Phi_n : D_n \to D_\infty^{D_\infty}$ for every natural number $n$. -/
noncomputable def phiStep :
    ∀ n : ℕ, DCPOHom (scottD n).toDCPO (DCPO.exp dInfty dInfty)
  | 0 =>
    ((DCPOHom.postcompHom dInfty (embInfty 0)).comp
      (DCPOHom.precompHom (scottD 0).toDCPO (projInfty 0))).comp (scottEmb 0)
  | n + 1 =>
    (DCPOHom.postcompHom dInfty (embInfty n)).comp
      (DCPOHom.precompHom (scottD n).toDCPO (projInfty n))

theorem phiStep_zero :
    phiStep 0 = (phiStep 1).comp (scottEmb 0) :=
  rfl

@[simp]
theorem phiStep_succ_apply (n : ℕ) (f : scottD (n + 1)) (σ : dInfty) :
    phiStep (n + 1) f σ = embInfty n (f (projInfty n σ)) :=
  rfl

/-- Successor compatibility $\Phi_{n+1} \circ \varepsilon_n = \Phi_n$. -/
theorem phiStep_succ (n : ℕ) :
    (phiStep (n + 1)).comp (scottEmb n) = phiStep n := by
  cases n with
  | zero => rfl
  | succ m =>
    apply DCPOHom.ext
    intro f
    apply DCPOHom.ext
    intro σ
    change embInfty (m + 1) (scottEmb m (f (scottProj m (projInfty (m + 1) σ)))) =
      embInfty m (f (projInfty m σ))
    have h1 : scottProj m (projInfty (m + 1) σ) = projInfty m σ :=
      congrArg (fun φ ↦ φ σ) (proj_comp_projInfty m)
    have h2 : embInfty (m + 1) (scottEmb m (f (projInfty m σ))) =
        embInfty m (f (projInfty m σ)) :=
      congrArg (fun φ ↦ φ (f (projInfty m σ))) (embInfty_comp_emb m)
    rw [h1, h2]

/-- General cocone compatibility $\Phi_m \circ \varepsilon_{n,m} = \Phi_n$ for $n \le m$. -/
theorem phiStep_comp_embLe {n m : ℕ} (h : n ≤ m) :
    (phiStep m).comp (scottEmbLe h) = phiStep n := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp h
    apply DCPOHom.ext
    intro x
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · apply DCPOHom.ext
      intro x
      simp
    · have h' : n ≤ m := Nat.lt_succ_iff.mp hlt
      rw [scottEmbLe_succ_right h' h, ← DCPOHom.comp_assoc, phiStep_succ m, ih h']

/-- The Scott continuous map $\Phi : D_\infty \to D_\infty^{D_\infty}$ induced by `phiStep`. -/
noncomputable def phi : DCPOHom dInfty (DCPO.exp dInfty dInfty) :=
  Bilimit.coconeHom epDiagram phiStep (@phiStep_comp_embLe)

@[simp]
theorem phi_comp_embInfty (n : ℕ) :
    phi.comp (embInfty n) = phiStep n :=
  Bilimit.coconeHom_comp_embInfty epDiagram phiStep (@phiStep_comp_embLe) n

/-- Uniqueness of $\Phi : D_\infty \to D_\infty^{D_\infty}$ as the mediating cocone map. -/
theorem phi_unique (k : DCPOHom dInfty (DCPO.exp dInfty dInfty))
    (hk : ∀ n : ℕ, k.comp (embInfty n) = phiStep n) :
    k = phi :=
  Bilimit.coconeHom_unique epDiagram phiStep (@phiStep_comp_embLe) k hk

theorem isChain_phiStep (σ : dInfty) :
    IsChain (P := DCPO.exp dInfty dInfty) (fun n : ℕ ↦ phiStep n (projInfty n σ)) := by
  intro n
  have hcompat : scottProj n (projInfty (n + 1) σ) = projInfty n σ :=
    congrArg (fun φ ↦ φ σ) (proj_comp_projInfty n)
  have hstep : phiStep (n + 1) (scottEmb n (projInfty n σ)) = phiStep n (projInfty n σ) :=
    congrArg (fun φ ↦ φ (projInfty n σ)) (phiStep_succ n)
  calc
    phiStep n (projInfty n σ)
      = phiStep (n + 1) (scottEmb n (scottProj n (projInfty (n + 1) σ))) := by
          rw [hcompat, hstep]
    _ ≤ phiStep (n + 1) (projInfty (n + 1) σ) :=
          (phiStep (n + 1)).monotone (scottEmb_comp_scottProj_le n (projInfty (n + 1) σ))

theorem isChain_phiStep_succ (σ : dInfty) :
    IsChain (P := DCPO.exp dInfty dInfty)
      (fun n : ℕ ↦ phiStep (n + 1) (projInfty (n + 1) σ)) :=
  fun n ↦ isChain_phiStep σ (n + 1)

/-- Characterization $\Phi(\sigma) = \bigsqcup_{n : \mathbb{N}} \Phi_{n+1}(\sigma_{n+1})$. -/
theorem phi_eq_sup (σ : dInfty) :
    phi σ = (DCPO.exp dInfty dInfty).chainSup
      (fun n : ℕ ↦ phiStep (n + 1) (projInfty (n + 1) σ)) (isChain_phiStep_succ σ) := by
  have hdir : IsDirected (P := DCPO.exp dInfty dInfty)
      (fun n : ℕ ↦ phiStep n (projInfty n σ)) :=
    ⟨⟨0⟩, fun i j ↦ ⟨max i j,
      (isChain_phiStep σ).monotone (le_max_left i j),
      (isChain_phiStep σ).monotone (le_max_right i j)⟩⟩
  have h1 : phi σ = (DCPO.exp dInfty dInfty).chainSup
      (fun n : ℕ ↦ phiStep n (projInfty n σ)) (isChain_phiStep σ) :=
    sup_eq_chainSup (D := DCPO.exp dInfty dInfty)
      (fun n : ℕ ↦ phiStep n (projInfty n σ)) hdir (isChain_phiStep σ)
  exact h1.trans
    (chainSup_shift (fun n : ℕ ↦ phiStep n (projInfty n σ)) (isChain_phiStep σ)).symm

/-! ### The Map $\Psi : D_\infty^{D_\infty} \to D_\infty$ -/

/-- The cone components $\Psi_n : D_\infty^{D_\infty} \to D_n$ for every natural number $n$. -/
noncomputable def psiStep :
    ∀ n : ℕ, DCPOHom (DCPO.exp dInfty dInfty) (scottD n).toDCPO
  | 0 =>
    (scottProj 0).comp
      ((DCPOHom.postcompHom (scottD 0).toDCPO (projInfty 0)).comp
        (DCPOHom.precompHom dInfty (embInfty 0)))
  | n + 1 =>
    (DCPOHom.postcompHom (scottD n).toDCPO (projInfty n)).comp
      (DCPOHom.precompHom dInfty (embInfty n))

theorem psiStep_zero :
    psiStep 0 = (scottProj 0).comp (psiStep 1) :=
  rfl

@[simp]
theorem psiStep_succ_apply (n : ℕ) (f : DCPO.exp dInfty dInfty) (x : scottD n) :
    psiStep (n + 1) f x = projInfty n (f (embInfty n x)) :=
  rfl

/-- Successor compatibility $\pi_n \circ \Psi_{n+1} = \Psi_n$. -/
theorem proj_comp_psiStep_succ (n : ℕ) :
    (scottProj n).comp (psiStep (n + 1)) = psiStep n := by
  cases n with
  | zero => rfl
  | succ m =>
    apply DCPOHom.ext
    intro f
    apply DCPOHom.ext
    intro x
    change scottProj m (projInfty (m + 1) (f (embInfty (m + 1) (scottEmb m x)))) =
      projInfty m (f (embInfty m x))
    have h1 : embInfty (m + 1) (scottEmb m x) = embInfty m x :=
      congrArg (fun φ ↦ φ x) (embInfty_comp_emb m)
    have h2 : scottProj m (projInfty (m + 1) (f (embInfty m x))) =
        projInfty m (f (embInfty m x)) :=
      congrArg (fun φ ↦ φ (f (embInfty m x))) (proj_comp_projInfty m)
    rw [h1, h2]

/-- General cone compatibility $\pi_{n,m} \circ \Psi_m = \Psi_n$ for $n \le m$. -/
theorem projLe_comp_psiStep {n m : ℕ} (h : n ≤ m) :
    (scottProjLe h).comp (psiStep m) = psiStep n := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp h
    apply DCPOHom.ext
    intro f
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · apply DCPOHom.ext
      intro f
      simp
    · have h' : n ≤ m := Nat.lt_succ_iff.mp hlt
      rw [scottProjLe_succ_right h' h, DCPOHom.comp_assoc, proj_comp_psiStep_succ m, ih h']

/-- The Scott continuous map $\Psi : D_\infty^{D_\infty} \to D_\infty$ induced by `psiStep`. -/
noncomputable def psi : DCPOHom (DCPO.exp dInfty dInfty) dInfty :=
  Bilimit.coneHom epDiagram psiStep (@projLe_comp_psiStep)

@[simp]
theorem psi_apply (f : DCPO.exp dInfty dInfty) (n : ℕ) :
    psi f n = psiStep n f :=
  rfl

theorem projInfty_psi (f : DCPO.exp dInfty dInfty) (n : ℕ) :
    projInfty n (psi f) = psiStep n f :=
  rfl

@[simp]
theorem projInfty_comp_psi (n : ℕ) :
    (projInfty n).comp psi = psiStep n :=
  Bilimit.projInfty_comp_coneHom epDiagram psiStep (@projLe_comp_psiStep) n

/-- Uniqueness of $\Psi : D_\infty^{D_\infty} \to D_\infty$ as the mediating cone map. -/
theorem psi_unique (k : DCPOHom (DCPO.exp dInfty dInfty) dInfty)
    (hk : ∀ n : ℕ, (projInfty n).comp k = psiStep n) :
    k = psi :=
  Bilimit.coneHom_unique epDiagram psiStep (@projLe_comp_psiStep) k hk

theorem isChain_embInfty_psiStep (f : DCPO.exp dInfty dInfty) :
    IsChain (P := dInfty) (fun n : ℕ ↦ embInfty n (psiStep n f)) :=
  fun n ↦ Bilimit.embInfty_projInfty_mono epDiagram (psi f) (Nat.le_succ n)

theorem isChain_embInfty_psiStep_succ (f : DCPO.exp dInfty dInfty) :
    IsChain (P := dInfty) (fun n : ℕ ↦ embInfty (n + 1) (psiStep (n + 1) f)) :=
  fun n ↦ isChain_embInfty_psiStep f (n + 1)

/-- Characterization
$\Psi(f) = \bigsqcup_{n : \mathbb{N}} \varepsilon_{n+1,\infty}(\Psi_{n+1}(f))$. -/
theorem psi_eq_sup (f : DCPO.exp dInfty dInfty) :
    psi f = dInfty.chainSup
      (fun n : ℕ ↦ embInfty (n + 1) (psiStep (n + 1) f))
      (isChain_embInfty_psiStep_succ f) := by
  have h1 : psi f = dInfty.chainSup
      (fun n : ℕ ↦ embInfty n (psiStep n f)) (isChain_embInfty_psiStep f) :=
    (Bilimit.eq_sup_embInfty_projInfty epDiagram (psi f)).trans
      (sup_eq_chainSup (D := dInfty) (fun n : ℕ ↦ embInfty n (psiStep n f)) _
        (isChain_embInfty_psiStep f))
  exact h1.trans (chainSup_shift (fun n : ℕ ↦ embInfty n (psiStep n f))
    (isChain_embInfty_psiStep f)).symm

/-! ### Isomorphism $D_\infty \cong D_\infty^{D_\infty}$ -/

/-- $\Phi$ is a section of $\Psi$: $\Psi(\Phi(\sigma)) = \sigma$ for all $\sigma : D_\infty$. -/
theorem psi_phi (σ : dInfty) : psi (phi σ) = σ := by
  let a : ℕ → ℕ → dInfty := fun n m ↦
    embInfty (m + 1) (psiStep (m + 1) (phiStep (n + 1) (projInfty (n + 1) σ)))
  have hrow : ∀ n, IsChain (fun m ↦ a n m) :=
    fun n ↦ isChain_embInfty_psiStep_succ (phiStep (n + 1) (projInfty (n + 1) σ))
  have hcol : ∀ m, IsChain (fun n ↦ a n m) :=
    fun m n ↦ ((embInfty (m + 1)).comp (psiStep (m + 1))).monotone
      (isChain_phiStep_succ σ n)
  have hdiag : ∀ n, a n n = embInfty (n + 1) (projInfty (n + 1) σ) := by
    intro n
    have hinner :
        psiStep (n + 1) (phiStep (n + 1) (projInfty (n + 1) σ)) = projInfty (n + 1) σ := by
      apply DCPOHom.ext
      intro x
      simp
    exact congrArg (embInfty (n + 1)) hinner
  have hchain_emb : IsChain (P := dInfty) (fun n : ℕ ↦ embInfty n (projInfty n σ)) :=
    fun n ↦ Bilimit.embInfty_projInfty_mono epDiagram σ (Nat.le_succ n)
  have hchain_emb_succ :
      IsChain (P := dInfty) (fun n : ℕ ↦ embInfty (n + 1) (projInfty (n + 1) σ)) :=
    fun n ↦ hchain_emb (n + 1)
  calc
    psi (phi σ)
      = psi ((DCPO.exp dInfty dInfty).chainSup
          (fun n : ℕ ↦ phiStep (n + 1) (projInfty (n + 1) σ)) (isChain_phiStep_succ σ)) := by
          rw [phi_eq_sup σ]
    _ = dInfty.chainSup
          (fun n ↦ psi (phiStep (n + 1) (projInfty (n + 1) σ)))
          (fun n ↦ psi.monotone (isChain_phiStep_succ σ n)) :=
          psi.map_chainSup _ (isChain_phiStep_succ σ)
    _ = dInfty.chainSup
          (fun n ↦ dInfty.chainSup (fun m ↦ a n m) (hrow n))
          (isChain_rowSup a hrow hcol) :=
          chainSup_congr _ _ fun n ↦ psi_eq_sup (phiStep (n + 1) (projInfty (n + 1) σ))
    _ = dInfty.chainSup (fun n ↦ a n n) (isChain_diag a hrow hcol) :=
          (chainSup_diag a hrow hcol).symm
    _ = dInfty.chainSup
          (fun n : ℕ ↦ embInfty (n + 1) (projInfty (n + 1) σ)) hchain_emb_succ :=
          chainSup_congr _ _ hdiag
    _ = dInfty.chainSup (fun n : ℕ ↦ embInfty n (projInfty n σ)) hchain_emb :=
          chainSup_shift (fun n : ℕ ↦ embInfty n (projInfty n σ)) hchain_emb
    _ = σ :=
          ((Bilimit.eq_sup_embInfty_projInfty epDiagram σ).trans
            (sup_eq_chainSup (D := dInfty) (fun n : ℕ ↦ embInfty n (projInfty n σ)) _
              hchain_emb)).symm

/-- $\Psi$ is a section of $\Phi$: $\Phi(\Psi(f)) = f$ for all $f : D_\infty^{D_\infty}$. -/
theorem phi_psi (f : DCPO.exp dInfty dInfty) : phi (psi f) = f := by
  let b : ℕ → ℕ → DCPO.exp dInfty dInfty := fun n m ↦
    phiStep (m + 1) (projInfty (m + 1) (embInfty (n + 1) (psiStep (n + 1) f)))
  have hrow_b : ∀ n, IsChain (fun m ↦ b n m) :=
    fun n ↦ isChain_phiStep_succ (embInfty (n + 1) (psiStep (n + 1) f))
  have hcol_b : ∀ m, IsChain (fun n ↦ b n m) := by
    intro m n
    exact (phiStep (m + 1)).monotone
      ((projInfty (m + 1)).monotone (isChain_embInfty_psiStep_succ f n))
  have hdiag_b : ∀ n, b n n = phiStep (n + 1) (psiStep (n + 1) f) := by
    intro n
    have hinner :
        projInfty (n + 1) (embInfty (n + 1) (psiStep (n + 1) f)) = psiStep (n + 1) f :=
      projInfty_embInfty (n + 1) (psiStep (n + 1) f)
    exact congrArg (phiStep (n + 1)) hinner
  have hchain_ps : IsChain (P := DCPO.exp dInfty dInfty)
      (fun n : ℕ ↦ phiStep (n + 1) (psiStep (n + 1) f)) := by
    intro n
    dsimp only
    rw [← hdiag_b n, ← hdiag_b (n + 1)]
    exact isChain_diag b hrow_b hcol_b n
  have hstep1 : phi (psi f) = (DCPO.exp dInfty dInfty).chainSup
      (fun n : ℕ ↦ phiStep (n + 1) (psiStep (n + 1) f)) hchain_ps := by
    calc
      phi (psi f)
        = phi (dInfty.chainSup
            (fun n : ℕ ↦ embInfty (n + 1) (psiStep (n + 1) f))
            (isChain_embInfty_psiStep_succ f)) := by
            rw [psi_eq_sup f]
      _ = (DCPO.exp dInfty dInfty).chainSup
            (fun n ↦ phi (embInfty (n + 1) (psiStep (n + 1) f)))
            (fun n ↦ phi.monotone (isChain_embInfty_psiStep_succ f n)) :=
            phi.map_chainSup _ (isChain_embInfty_psiStep_succ f)
      _ = (DCPO.exp dInfty dInfty).chainSup
            (fun n ↦ (DCPO.exp dInfty dInfty).chainSup (fun m ↦ b n m) (hrow_b n))
            (isChain_rowSup b hrow_b hcol_b) :=
            chainSup_congr _ _ fun n ↦ phi_eq_sup (embInfty (n + 1) (psiStep (n + 1) f))
      _ = (DCPO.exp dInfty dInfty).chainSup (fun n ↦ b n n) (isChain_diag b hrow_b hcol_b) :=
            (chainSup_diag b hrow_b hcol_b).symm
      _ = (DCPO.exp dInfty dInfty).chainSup
            (fun n : ℕ ↦ phiStep (n + 1) (psiStep (n + 1) f)) hchain_ps :=
            chainSup_congr _ _ hdiag_b
  rw [hstep1]
  apply DCPOHom.ext
  intro σ
  rw [DCPO.exp_chainSup_apply]
  let p : ℕ → DCPOHom dInfty dInfty := fun n ↦ (embInfty n).comp (projInfty n)
  have hp_chain : ∀ τ : dInfty, IsChain (P := dInfty) (fun n ↦ p n τ) :=
    fun τ n ↦ Bilimit.embInfty_projInfty_mono epDiagram τ (Nat.le_succ n)
  have hp_sup : ∀ τ : dInfty, dInfty.chainSup (fun n ↦ p n τ) (hp_chain τ) = τ :=
    fun τ ↦ ((Bilimit.eq_sup_embInfty_projInfty epDiagram τ).trans
      (sup_eq_chainSup (D := dInfty) (fun n ↦ p n τ) _ (hp_chain τ))).symm
  let c : ℕ → ℕ → dInfty := fun m n ↦ p m (f (p n σ))
  have hrow_c : ∀ m, IsChain (fun n ↦ c m n) :=
    fun m n ↦ (p m).monotone (f.monotone (hp_chain σ n))
  have hcol_c : ∀ n, IsChain (fun m ↦ c m n) :=
    fun n m ↦ hp_chain (f (p n σ)) m
  have hdiag_c : ∀ n, phiStep (n + 1) (psiStep (n + 1) f) σ = c n n :=
    fun _ ↦ rfl
  calc
    dInfty.chainSup (fun n ↦ phiStep (n + 1) (psiStep (n + 1) f) σ)
        (fun n ↦ hchain_ps n σ)
      = dInfty.chainSup (fun n ↦ c n n) (isChain_diag c hrow_c hcol_c) :=
          chainSup_congr _ _ hdiag_c
    _ = dInfty.chainSup (fun m ↦ dInfty.chainSup (fun n ↦ c m n) (hrow_c m))
          (isChain_rowSup c hrow_c hcol_c) :=
          chainSup_diag c hrow_c hcol_c
    _ = dInfty.chainSup (fun m ↦ p m (f σ)) (hp_chain (f σ)) := by
          refine chainSup_congr _ _ fun m ↦ ?_
          exact (((p m).comp f).map_chainSup (fun n ↦ p n σ) (hp_chain σ)).symm.trans
            (congrArg ((p m).comp f) (hp_sup σ))
    _ = f σ := hp_sup (f σ)

/-- Scott's $D_\infty$ is isomorphic to its self-exponential $D_\infty^{D_\infty}$. -/
noncomputable def dInftyIsoSelfExp : DCPOIso dInfty (DCPO.exp dInfty dInfty) where
  toFun := phi
  invFun := psi
  left_inv := psi_phi
  right_inv := phi_psi

/-! ### Nontriviality and Local Smallness of $D_\infty$ -/

/-- The element $\varepsilon_{0,\infty}(\eta(\star)) : D_\infty$ is distinct from
$\bot_{D_\infty}$. -/
theorem embInfty_zero_eta_ne_bot :
    embInfty 0 (Lifting.eta.{0, 0} PUnit.unit) ≠ pointedDInfty.bot := by
  intro h
  let x : scottD 0 := Lifting.eta.{0, 0} PUnit.unit
  have h1 : projInfty 0 (embInfty 0 x) = projInfty 0 pointedDInfty.bot :=
    congrArg (projInfty 0) h
  rw [projInfty_embInfty 0 x, projInfty_pointedDInfty_bot 0] at h1
  exact ((lifting_eq_iff _ _).mp h1).1.mp trivial

/-- Scott's $D_\infty$ is nontrivial (has at least two distinct elements). -/
instance instNontrivialDInfty : Nontrivial dInfty :=
  ⟨⟨embInfty 0 (Lifting.eta.{0, 0} PUnit.unit), pointedDInfty.bot,
    embInfty_zero_eta_ne_bot⟩⟩

/-- Every `scottD n` is locally small. -/
noncomputable def scottD_isLocallySmall : ∀ n : ℕ, (scottD n).toDCPO.IsLocallySmall
  | 0 => Lifting.isLocallySmall PUnit.{1}
  | _ + 1 => fun f g ↦ ⟨PLift (f ≤ g), Equiv.ulift.{1, 0}.symm⟩

/-- Scott's $D_\infty$ is locally small. -/
noncomputable def dInfty_isLocallySmall : dInfty.IsLocallySmall :=
  Bilimit.isLocallySmall epDiagram scottD_isLocallySmall

end ScottDInfty

end Papers.arxiv_2407_06952
