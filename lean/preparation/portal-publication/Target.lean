import Mathlib

/-- An array is swept by columns, with bonds only between consecutive columns. -/
def HardinA229640.within : Finset (Fin 4 × Fin 4) := ∅

def HardinA229640.between : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun e => e.1.val ≤ e.2.val + 1 ∧ e.2.val ≤ e.1.val + 1

abbrev HardinA229640.Column (q k : ℕ) := Fin k → Fin q

def HardinA229640.bondDefects {q k : ℕ} (E : Finset (Fin k × Fin k)) (r t : HardinA229640.Column q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def HardinA229640.tailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) : HardinA229640.Column q k → List (HardinA229640.Column q k) → ℕ
  | _, [] => 0
  | r, t :: ts => HardinA229640.bondDefects V r t + HardinA229640.bondDefects H t t + HardinA229640.tailDefects H V t ts

def HardinA229640.defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) : List (HardinA229640.Column q k) → ℕ
  | [] => 0
  | r :: rs => HardinA229640.bondDefects H r r + HardinA229640.tailDefects H V r rs

/-- Every smaller colour must already occur at an earlier site. -/
def HardinA229640.Canonical {C : Type*} [LT C] {k : ℕ} (P : C → Fin k) : Prop :=
  ∀ i b, b < P i → ∃ j, j < i ∧ P j = b

/-- Count the literal arrays with two equal-colour bonds using row-major order. -/
def HardinA229640.count (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin 4 × Fin n → Fin 3 =>
    @HardinA229640.Canonical (Fin 4 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold HardinA229640.Canonical; infer_instance
  (Finset.univ.filter fun A : Fin 4 × Fin n → Fin 3 =>
    HardinA229640.defects HardinA229640.within HardinA229640.between (List.ofFn fun j i => A (i, j)) = 2 ∧
    (@HardinA229640.Canonical (Fin 4 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

/-- The empirical recurrence of OEIS A229640 at every index at least 22. -/
def wishpool_target_prop : Prop :=
  ∀ t : ℕ,
    (HardinA229640.count (t + 22) : ℤ) =
      9 * HardinA229640.count (t + 21) + 21 * HardinA229640.count (t + 20) - 270 * HardinA229640.count (t + 19)
      - 357 * HardinA229640.count (t + 18) + 2967 * HardinA229640.count (t + 17) + 4906 * HardinA229640.count (t + 16)
      - 10083 * HardinA229640.count (t + 15) - 18957 * HardinA229640.count (t + 14) + 15750 * HardinA229640.count (t + 13)
      + 31293 * HardinA229640.count (t + 12) - 13335 * HardinA229640.count (t + 11) - 23929 * HardinA229640.count (t + 10)
      + 6426 * HardinA229640.count (t + 9) + 7824 * HardinA229640.count (t + 8) - 1336 * HardinA229640.count (t + 7)
      - 1152 * HardinA229640.count (t + 6) + 96 * HardinA229640.count (t + 5) + 64 * HardinA229640.count (t + 4)
