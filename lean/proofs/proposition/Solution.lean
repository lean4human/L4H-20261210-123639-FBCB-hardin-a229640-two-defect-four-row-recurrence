-- trureturing-ref: 15136268f744b344667e57a03ba06c7f512dc705
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P4a.HardinA229640Strip

open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P4a
open D5.S3.StatisticalMechanics.Potts.StripDefects

private theorem bond_defects_eq {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r t : Fin k → Fin q) :
    HardinA229640.bondDefects E r t = DefectTransfer.bondDefects E r t := rfl

private theorem tail_defects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (r : Fin k → Fin q) (rs : List (Fin k → Fin q)) :
    HardinA229640.tailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
  induction rs generalizing r with
  | nil => rfl
  | cons t ts ih =>
      simp only [HardinA229640.tailDefects, DefectTransfer.tailDefects,
        bond_defects_eq, ih]

private theorem defects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (rs : List (Fin k → Fin q)) :
    HardinA229640.defects H V rs = DefectTransfer.defects H V rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
      simp only [HardinA229640.defects, DefectTransfer.defects,
        bond_defects_eq, tail_defects_eq]

private theorem count_eq (n : ℕ) :
    HardinA229640.count n = HardinA229640Strip.a n := by
  unfold HardinA229640.count HardinA229640Strip.a
  apply congrArg Finset.card
  apply Finset.ext
  intro A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show HardinA229640.within = HardinA229537StripData.horizontal by rfl]
  rw [show HardinA229640.between = HardinA229537StripData.between by rfl]
  rw [defects_eq]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simpa only [count_eq] using HardinA229640Strip.result t
