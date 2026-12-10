import Mathlib

-- Grid and height predicates adapted from the TrureTuring Miura formalization,
-- which credits Chakshu Gupta's lab sources under CC BY 4.0.
-- https://creativecommons.org/licenses/by/4.0/

abbrev GuptaMiura.Cell (m n : ℕ) := Fin m × Fin n

variable {m n : ℕ}

def GuptaMiura.gdist (p q : GuptaMiura.Cell m n) : ℤ :=
  ((((p.1.val : ℤ) - q.1.val).natAbs + ((p.2.val : ℤ) - q.2.val).natAbs : ℕ) : ℤ)

def GuptaMiura.adj (p q : GuptaMiura.Cell m n) : Prop := GuptaMiura.gdist p q = 1

def GuptaMiura.IsHeight (h : GuptaMiura.Cell m n → ℤ) : Prop :=
  ∀ p q, GuptaMiura.adj p q → |h p - h q| = 1

def GuptaMiura.IsStrictLocalMin (h : GuptaMiura.Cell m n → ℤ)
    (p : GuptaMiura.Cell m n) : Prop :=
  ∀ q, GuptaMiura.adj p q → h q = h p + 1

def GuptaMiura.IsStrictLocalMax (h : GuptaMiura.Cell m n → ℤ)
    (p : GuptaMiura.Cell m n) : Prop :=
  ∀ q, GuptaMiura.adj p q → h q = h p - 1

def GuptaMiura.IsCanonicalHeight (h : GuptaMiura.Cell m n → ℤ) : Prop :=
  GuptaMiura.IsHeight h ∧ ∀ p : GuptaMiura.Cell m n, p.1.val = 0 → p.2.val = 0 → h p = 0

noncomputable def GuptaMiura.minima (h : GuptaMiura.Cell m n → ℤ) :
    Finset (GuptaMiura.Cell m n) := by
  classical
  exact Finset.univ.filter (GuptaMiura.IsStrictLocalMin h)

noncomputable def GuptaMiura.maxima (h : GuptaMiura.Cell m n → ℤ) :
    Finset (GuptaMiura.Cell m n) := by
  classical
  exact Finset.univ.filter (GuptaMiura.IsStrictLocalMax h)

/-- Each disjunct tests one physical side in one-based coordinates. -/
def GuptaMiura.MinimaShareSide (h : GuptaMiura.Cell m n → ℤ) : Prop :=
  (∀ p ∈ GuptaMiura.minima h, (p.1.val : ℤ) + 1 = 1) ∨
  (∀ p ∈ GuptaMiura.minima h, (p.1.val : ℤ) + 1 = (m : ℤ)) ∨
  (∀ p ∈ GuptaMiura.minima h, (p.2.val : ℤ) + 1 = 1) ∨
  (∀ p ∈ GuptaMiura.minima h, (p.2.val : ℤ) + 1 = (n : ℤ))

def GuptaMiura.Residual (a b : ℕ) (h : GuptaMiura.Cell m n → ℤ) : Prop :=
  GuptaMiura.IsCanonicalHeight h ∧ (GuptaMiura.minima h).card = a ∧
    (GuptaMiura.maxima h).card = b ∧ ¬ GuptaMiura.MinimaShareSide h

/-- Cardinality of the residual class of normalized height functions. -/
noncomputable def GuptaMiura.residualCount (a b m n : ℕ) : ℕ :=
  Nat.card {h : GuptaMiura.Cell m n → ℤ // GuptaMiura.Residual a b h}

/-- Conjecture 8.3 on the region of Lemma 8.2, with one polynomial per split. -/
def wishpool_target_prop : Prop :=
  ∀ d a b : ℕ, 5 ≤ d → 1 ≤ a → 1 ≤ b → a + b = d → a ≤ b →
    ∃ p : MvPolynomial (Fin 2) ℚ, p.totalDegree ≤ d - 3 ∧
      ∀ m n : ℕ, 2 * d - 1 ≤ m → 2 * d - 1 ≤ n →
        MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (m : ℚ) else (n : ℚ)) p =
          (GuptaMiura.residualCount a b m n : ℚ)
