---
doc_type: todos
version: "1.0"
last_updated: "2026-12-21"
mr_status:
  ready: false
  target_branch: dev
---

# Tasks and Epochs

Use the [conformance matrix](design/embedded-language-conformance.md) to qualify each supported backend.

Track [user stories](UserStories.md), [user flows](User-Flows.md), [deferred work](Backlog.md) and [completed work](CompletedTasks.md) separately.

## Active Epochs

### EPOCH-002 — Embedded language conformance

```yaml
epoch_id: EPOCH-002
title: "Embedded language conformance"
status: pending
priority: p1
user_story: US-002
user_flow: FLOW-002
created_at: "2026-12-21"
claimed_by: null
claimed_at: null
tasks:
  - id: TASK-002-1
    title: "Qualify grammar and parser behavior"
    status: pending
    notes: "#56, #57, #58, #59, #60"
    acceptance:
      - "The backend matrix records distinct readings, keyword precedence and associativity."
      - "The benchmark records time, peak allocation and deterministic policy results at documented boundaries."
  - id: TASK-002-2
    title: "Publish the frontend capability table"
    status: pending
    notes: "#61, #62, #63"
    acceptance:
      - "Character classes, intrinsic premises and options each have a test for support or a documented diagnostic."
      - "The carrier suite records the declared sort and expected value for standalone and nested literals."
  - id: TASK-002-3
    title: "Qualify the stable dependency set"
    status: pending
    notes: "#65. See the backlog for #64 and #66."
    acceptance:
      - "Stable build results name the crates, compiler and revision. Record any deferred measurements in the backlog."
  - id: TASK-002-4
    title: "Trace remaining codegen tests"
    status: pending
    notes: "#67 and F1R3FLY-io/f1r3node-rust#1458"
    acceptance:
      - "All eleven remaining cases have an isolated result and an owner. The two node cases remain cross-referenced."
  - id: TASK-002-5
    title: "Record the qualified dependency revision"
    status: pending
    notes: "F1R3FLY-io/f1r3node-rust#1461"
    acceptance:
      - "Each upstream disposition names a revision or an intentional restriction. The node owner has a compatibility matrix."
```

## Task States

| Status | Meaning | Next Action |
|--------|---------|-------------|
| `pending` | Not started | Available to claim |
| `in_progress` | Being worked on | Continue or handoff |
| `blocked` | Waiting on dependency | Check `blocked_by` |
| `review` | Ready for review | Review and approve |
| `complete` | Done | Move to CompletedTasks.md |

---

## Workflow

1. **Find next task**: Use `/nextTask` to identify the highest priority unclaimed task
2. **Claim task**: Set `claimed_by` and `claimed_at`, then set `status: in_progress`
3. **Implement**: Use `/implement` to execute with full context
4. **Complete**: Mark `status: complete` when acceptance criteria met
5. **Move epoch**: When all tasks complete, move the epoch to `docs/CompletedTasks.md`
