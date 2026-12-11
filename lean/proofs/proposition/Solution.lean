-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P4a.HardinA229640Strip

open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P4a

private theorem hardinA229640_count_eq (n : ℕ) :
    HardinA229640.count n = HardinA229640Strip.a n := by
  unfold HardinA229640.count HardinA229640Strip.a
  apply congrArg Finset.card
  apply Finset.ext
  intro A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simpa only [hardinA229640_count_eq] using HardinA229640Strip.result t
