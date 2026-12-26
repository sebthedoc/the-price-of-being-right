# Edition v53.53: Multi-machine execution and CPU/RAM limits on Swarm page

Published 26 December 2026, 13:55:20 UTC (building on Edition v53.52, commit `113b6b0`).

## What changed

- Updated `docs/swarm.html` to state clearly that only the small control plane (Top Lead Orchestrator, Conversation, and Heartbeat) is pinned to a single coordinator machine, while worker swarms span multiple connected machines that can join or disappear dynamically (including volunteer/community-lent compute).
- Highlighted that at hundreds of parallel agents, real throughput is frequently CPU- and RAM-bound (especially during large Lean 4 and Mathlib compilations and numerical searches), explaining why distributed scheduling, serialized Lean slots, and live resource monitoring matter.
