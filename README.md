# sat2-sprint

Fast exact 2-SAT solver for the make.fun "The 64-Instance 2-SAT Sprint" bounty.

- Token-literal parsing: literal tokens map straight to implication-graph
  nodes, so the hot path never converts literals with `int()`.
- Even-Itai-Shamir implication propagation with stamp-based closures and
  early UNSAT exit.
- Iterative Tarjan SCC fallback bounding the worst case at O(V + E).

Entry for https://make.fun/bounty/u-bryanphan-the-64-instance-2-sat-sprint-7fea93bb
