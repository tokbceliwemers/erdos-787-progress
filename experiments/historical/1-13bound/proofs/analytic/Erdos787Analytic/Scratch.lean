import Mathlib

open Finset

#check Fintype.sum_subtype
#check Finset.sum_attach
#check Fintype.sum_subtype_eq_sum_filter
#check Finset.sum_eq_zero_iff_of_nonneg
#check Finset.sum_pos_iff_of_nonneg
#check Finset.sum_filter_add_sum_filter_not
example {ι} [Fintype ι] (s:Finset ι)(f:ι→ℝ) : ∑ i : s, f i = ∑ i ∈ s, f i := by exact?
