/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.MetricSpace.Gluing
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity

/-!
# The disjoint union of two metrizable spaces is metrizable

Mathlib's `Metric.metricSpaceSum` puts on the disjoint union of two metric spaces a distance whose
uniform structure is that of the disjoint union. Applied to distances that induce the topologies
of two metrizable spaces, it shows that their disjoint union is metrizable.

## Main statements

* `Sum.metrizableSpace`: the disjoint union of two metrizable spaces is metrizable.
-/

public section

namespace Sum

/-- The disjoint union of two metrizable spaces is metrizable. -/
instance metrizableSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace Y] :
    TopologicalSpace.MetrizableSpace (X ⊕ Y) := by
  let := TopologicalSpace.metrizableSpaceMetric X
  let := TopologicalSpace.metrizableSpaceMetric Y
  let : MetricSpace (X ⊕ Y) := Metric.metricSpaceSum
  infer_instance

end Sum
