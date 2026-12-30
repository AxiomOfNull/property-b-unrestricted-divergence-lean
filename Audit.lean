import IndependentSemanticAudit
import Barrier.TailPrice
import Barrier.ThreeTests
import Barrier.DepthTail
import Barrier.TerminalEvent
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open Lean

-- Check transitive dependencies of project declarations, including definitions.
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut n : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  for modName in env.header.moduleNames, md in env.header.moduleData do
    if [`Asymptotic, `EXPERIMENTS, `Barrier, `Main, `IndependentSemanticAudit].any (fun m => m.isPrefixOf modName) then
      modules := modules + 1
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then throwError "non-replayable declaration {ci.name}"
        if let .axiomInfo _ := ci then throwError "project postulate {ci.name}"
        n := n + 1
        if let .thmInfo _ := ci then thms := thms + 1
        let axs ← collectAxioms ci.name
        let kind := if ci.isTheorem then "thm" else "decl"
        let refs := ci.getUsedConstantsAsSet.toArray.qsort Name.lt
        let xs := String.intercalate "," (axs.toList.map toString)
        let deps := String.intercalate "\t" (refs.toList.map toString)
        IO.println s!"PB-DECL\t{modName}\t{kind}\t{ci.name}\t{xs}\t{deps}"
        for ax in axs do
          unless allowed.contains ax do
            throwError "unapproved dependency {ax} in {ci.name}"
  unless thms > 0 do throwError "no project theorems found"
  logInfo m!"Checked {n} project declarations including {thms} theorem declarations in {modules} modules."

#check ErdosAsymptotic.flagship
#print axioms ErdosAsymptotic.flagship
#check independent_fixed_coefficient
#print axioms independent_fixed_coefficient
#check Barrier.target_meaning
#print axioms Barrier.target_meaning
#check Independent.meaning
#print axioms Independent.meaning
#check Barrier.counterexamples
#print axioms Barrier.counterexamples
#check Barrier.minima
#print axioms Barrier.minima
#check Barrier.Rows.grid13
#print axioms Barrier.Rows.grid13
#check Barrier.Rows.simultaneous
#print axioms Barrier.Rows.simultaneous
#check Barrier.adaptive_history
#print axioms Barrier.adaptive_history
#check Barrier.Clock.comparison
#print axioms Barrier.Clock.comparison
#check Barrier.Plant.budget
#print axioms Barrier.Plant.budget
#check Barrier.Plant.gridPaid
#print axioms Barrier.Plant.gridPaid
#check Barrier.Plant.Frame.Chosen.dominated
#print axioms Barrier.Plant.Frame.Chosen.dominated
#check Barrier.Array.lemmaM
#print axioms Barrier.Array.lemmaM
#check Barrier.Array.lemmaE
#print axioms Barrier.Array.lemmaE
#check Barrier.Series.transfer
#print axioms Barrier.Series.transfer
#check Barrier.Product.statistic_bound
#print axioms Barrier.Product.statistic_bound
#check Barrier.Product.list_obstruction
#print axioms Barrier.Product.list_obstruction
#check Barrier.Plant.grid_obstruction
#print axioms Barrier.Plant.grid_obstruction
#check Barrier.Rows.rare_success
#print axioms Barrier.Rows.rare_success
#check Barrier.Sign.cube
#print axioms Barrier.Sign.cube
#check Barrier.Sign.twelve
#print axioms Barrier.Sign.twelve
#print Barrier.Goal901
#print Barrier.Goal629
#print Barrier.Rows.RegularGrid
#print Independent.Hypergraphs
#print Independent.Lists

#check Barrier.Sign.high_degree
#print axioms Barrier.Sign.high_degree
#print axioms Barrier.Sign.missed_side
#check Barrier.Restrict.normal_stop
#print axioms Barrier.Restrict.normal_stop
#print axioms Barrier.Restrict.single_step
#print axioms Barrier.Restrict.pair_step
#print Barrier.Restrict.Step

#check Barrier.Restrict.signed_restriction
#print axioms Barrier.Restrict.signed_restriction
#check Barrier.Arena.optimize
#print axioms Barrier.Arena.optimize
#check Barrier.Arena.contest
#print axioms Barrier.Arena.contest
#check Barrier.Arena.alternative
#print axioms Barrier.Arena.alternative
#check Barrier.Arena.split_witness
#print axioms Barrier.Arena.split_witness
#check Barrier.Rows.fourth_slot
#print axioms Barrier.Rows.fourth_slot
#check Barrier.Triples.Trial.master_count
#print axioms Barrier.Triples.Trial.master_count
#check Barrier.Triples.Plan.integrate
#print axioms Barrier.Triples.Plan.integrate
#check Barrier.Rows.contact_integral
#print axioms Barrier.Rows.contact_integral
#check Barrier.Sign.Full.screened
#print axioms Barrier.Sign.Full.screened
#check Barrier.Rows.screen_integral
#print axioms Barrier.Rows.screen_integral
#check Barrier.Arena.Expense.pays
#print axioms Barrier.Arena.Expense.pays
#check Barrier.Rows.supply_cover
#print axioms Barrier.Rows.supply_cover
#check Barrier.Rows.cutoff
#print axioms Barrier.Rows.cutoff
#check Barrier.Rows.no_supply
#print axioms Barrier.Rows.no_supply
#check Barrier.no_realization
#print axioms Barrier.no_realization
#check Barrier.failure_forces
#print axioms Barrier.failure_forces
#check Barrier.Factory.fixed_cut
#print axioms Barrier.Factory.fixed_cut
#check Barrier.Factory.realizes
#print axioms Barrier.Factory.realizes
#check Barrier.frontier
#print axioms Barrier.frontier
#check Barrier.Factory.center_bound
#print axioms Barrier.Factory.center_bound
#check Barrier.Factory.row_budget
#print axioms Barrier.Factory.row_budget
#check Barrier.Factory.restricted_penalty
#print axioms Barrier.Factory.restricted_penalty
#check Barrier.Factory.balance
#print axioms Barrier.Factory.balance
#check Barrier.Factory.pays
#print axioms Barrier.Factory.pays
#print Barrier.Chosen
#print Barrier.Restrict.Pruned
#print Barrier.Factory.Available
#print Barrier.Factory.priced
#check Barrier.Factory.marginals
#print axioms Barrier.Factory.marginals
#check Barrier.Factory.sharing
#print axioms Barrier.Factory.sharing
#check Barrier.Factory.regular
#print axioms Barrier.Factory.regular
#check Barrier.Factory.fund
#print axioms Barrier.Factory.fund
#check Barrier.Factory.project
#print axioms Barrier.Factory.project
#check Barrier.unpaid
#print axioms Barrier.unpaid
#check Barrier.of_preparation
#print axioms Barrier.of_preparation
#print Barrier.Factory.Funded
#print Barrier.Factory.Prepared
#print Barrier.Preparation
#check Barrier.Factory.horizon
#print axioms Barrier.Factory.horizon
#check Barrier.Factory.front_bound
#print axioms Barrier.Factory.front_bound
#check Barrier.Factory.tilt_window
#print axioms Barrier.Factory.tilt_window
#check Barrier.Factory.pair_cap
#print axioms Barrier.Factory.pair_cap
#check Barrier.Factory.fourth_rebate
#print axioms Barrier.Factory.fourth_rebate
#check Barrier.Factory.both
#print axioms Barrier.Factory.both
#check Barrier.Factory.common_signs
#print axioms Barrier.Factory.common_signs
#check Barrier.Factory.costs
#print axioms Barrier.Factory.costs
#check Barrier.Factory.invoice
#print axioms Barrier.Factory.invoice
#check Barrier.Factory.funded_of_total
#print axioms Barrier.Factory.funded_of_total
#print Barrier.Factory.RangeData
#print Barrier.Factory.levelPrice
#print Barrier.Arena.Expense.total
#check Barrier.Factory.low_rate
#print axioms Barrier.Factory.low_rate
#check Barrier.Factory.damped
#print axioms Barrier.Factory.damped
#check Barrier.Factory.factor_bound
#print axioms Barrier.Factory.factor_bound
#check Barrier.Factory.decay
#print axioms Barrier.Factory.decay
#check Barrier.Factory.sharp
#print axioms Barrier.Factory.sharp
#check Barrier.Factory.combine_tail
#print axioms Barrier.Factory.combine_tail

#print Barrier.ThreeTests
#print Barrier.ShortCut.unresolved
#print Barrier.ShortCut.cost
#print Barrier.ShortCut.leftOver
#check Barrier.Factory.rectangles
#print axioms Barrier.Factory.rectangles
#check Barrier.Factory.invoice_bound
#print axioms Barrier.Factory.invoice_bound
#check Barrier.Factory.sufficient_mass
#print axioms Barrier.Factory.sufficient_mass
#check Barrier.Factory.select
#print axioms Barrier.Factory.select
#check Barrier.ShortCut.warning_bound
#print axioms Barrier.ShortCut.warning_bound
#check Barrier.ShortCut.pack_grid
#print axioms Barrier.ShortCut.pack_grid
#check Barrier.ShortCut.risk_bound
#print axioms Barrier.ShortCut.risk_bound
#check Barrier.ShortCut.obstacle_split
#print axioms Barrier.ShortCut.obstacle_split
#check Barrier.ShortCut.urgent_rank
#print axioms Barrier.ShortCut.urgent_rank
#check Barrier.ShortCut.full_rate
#print axioms Barrier.ShortCut.full_rate
#check Barrier.ShortCut.broad_price
#print axioms Barrier.ShortCut.broad_price
#check Barrier.ShortCut.remainder_bound
#print axioms Barrier.ShortCut.remainder_bound
#check Barrier.prepare_of_cut
#print axioms Barrier.prepare_of_cut
#check Barrier.of_uniform_cut
#print axioms Barrier.of_uniform_cut
#check Barrier.prepare_of_remainder
#print axioms Barrier.prepare_of_remainder
#check Barrier.of_remainder
#print axioms Barrier.of_remainder
#check Barrier.prepare_of_three_tests
#print axioms Barrier.prepare_of_three_tests
#check Barrier.of_three_tests
#print axioms Barrier.of_three_tests
#check Independent.meaning
#print axioms Independent.meaning

#print Barrier.TwoTests
#print Barrier.Deep.pending
#print Barrier.Deep.jamCost
#check Barrier.Deep.jam_bound
#print axioms Barrier.Deep.jam_bound
#check Barrier.Deep.cell_sum
#print axioms Barrier.Deep.cell_sum
#check Barrier.Deep.depth_tail
#print axioms Barrier.Deep.depth_tail
#check Barrier.Deep.summable_depth
#print axioms Barrier.Deep.summable_depth
#check Barrier.Deep.pay_jam
#print axioms Barrier.Deep.pay_jam
#check Barrier.three_of_two_tests
#print axioms Barrier.three_of_two_tests
#check Barrier.prepare_of_two_tests
#print axioms Barrier.prepare_of_two_tests
#check Barrier.of_two_tests
#print axioms Barrier.of_two_tests

#check Barrier.Close.capture
#print axioms Barrier.Close.capture
#check Barrier.Close.Control.growing_integral
#print axioms Barrier.Close.Control.growing_integral
#check Barrier.Close.Control.growing_sum
#print axioms Barrier.Close.Control.growing_sum
#check Barrier.Close.route
#print axioms Barrier.Close.route
#check Barrier.Close.Control.terminal_event
#print axioms Barrier.Close.Control.terminal_event
#check Barrier.Close.Control.both
#print axioms Barrier.Close.Control.both
#check Barrier.Close.choose_levels
#print axioms Barrier.Close.choose_levels

#print ErdosAsymptotic.PropertyB
#print ErdosAsymptotic.Uniform
#print ErdosAsymptotic.scale
#print ErdosAsymptotic.ListColorable
#print Barrier.badSizes
#print Barrier.badOrders
#print Barrier.m
#print Barrier.Nlist
#print Barrier.Diverges
#print Barrier.Goal901
#print Barrier.Goal629
#print Barrier.TwoTests
#print Independent.properWith
#print Independent.chooses
#print Independent.choiceNumber
#print Independent.numberedOrders
#print Independent.threeSizes
#check Barrier.Close.Ready.account
#print axioms Barrier.Close.Ready.account
#check Barrier.Close.choose_clock
#print axioms Barrier.Close.choose_clock
#check Barrier.two_tests
#print axioms Barrier.two_tests
#print Barrier.two_tests
#check Barrier.unrestricted
#print axioms Barrier.unrestricted
#print Barrier.unrestricted
#check Barrier.erdos901
#print axioms Barrier.erdos901
#print Barrier.erdos901
#check Barrier.erdos629
#print axioms Barrier.erdos629
#print Barrier.erdos629
#check Barrier.m_diverges
#print axioms Barrier.m_diverges
#print Barrier.m_diverges
#check Barrier.list_diverges
#print axioms Barrier.list_diverges
#print Barrier.list_diverges
#check Barrier.flagship
#print axioms Barrier.flagship
#print Barrier.flagship
#check Independent.proper_two
#print axioms Independent.proper_two
#print Independent.proper_two
#check Independent.exactly_three
#print axioms Independent.exactly_three
#print Independent.exactly_three
#check Independent.exactly_lists
#print axioms Independent.exactly_lists
#print Independent.exactly_lists
#check Independent.numbered_minima
#print axioms Independent.numbered_minima
#print Independent.numbered_minima
#check Independent.simultaneous
#print axioms Independent.simultaneous
#print Independent.simultaneous
#check Independent.strict_minima
#print axioms Independent.strict_minima
#print Independent.strict_minima
#check Independent.numbered_divergence
#print axioms Independent.numbered_divergence
#print Independent.numbered_divergence
