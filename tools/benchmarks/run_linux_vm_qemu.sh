#!/usr/bin/env bash


QEMU_CMD=qemu-system-riscv64
KERNEL=/run/media/userdata-mmcblk0p4/evaluation/Image_cove_main
#DRIVE=/run/media/userdata-mmcblk0p4/evaluation/rootfs_50G.ext2
#DRIVE=/run/media/userdata-mmcblk0p4/evaluation/rootfs_sato.ext4
DRIVE=/run/media/sda1/mvle/evaluation/rootfs_sato.nginx.ext4
#DRIVE=/run/media/sda1/mvle/evaluation/rootfs_sato.strace.ext4
#INITRAMFS=/run/media/sda1/evaluation/rootfs.cpio
TAP=/run/media/userdata-mmcblk0p4/evaluation/cove_main_tap

HOST_PORT="$((3000 + RANDOM % 3000))"
INTERACTIVE="-nographic"
SMP=1
MEMORY=5G

for i in "$@"; do
  case $i in
    -e=*|--debug-port=*)
      DEBUG_PORT="${i#*=}"
      DEBUG_OPTIONS="-gdb tcp::${DEBUG_PORT} -S -d in_asm -D debug.log"
      echo ${DEBUG_OPTIONS}
      shift
      ;;
    --host-port=*)
      HOST_PORT="${i#*=}"
      shift
      ;;
    -s=*|--smp=*)
      SMP="${i#*=}"
      shift
      ;;
    -m=*|--memory=*)
      MEMORY="${i#*=}"
      shift
      ;;
    --daemonize*)
      INTERACTIVE="-daemonize -display none"
      shift
      ;;
    -*|--*)
      echo "Unknown option $i"
      exit 1
      ;;
    *)
      ;;
  esac
done

echo "SSH port: ${HOST_PORT}"
echo "Number of cores assigned to the guest: ${SMP}"
# 262144
${QEMU_CMD} ${DEBUG_OPTIONS} \
    ${INTERACTIVE} \
    --enable-kvm \
    -machine virt,cove=true,cove-tap-filename=${TAP} -cpu rv64,sstc=false,f=true -smp ${SMP} -m ${MEMORY} \
    -kernel ${KERNEL} \
    -global virtio-mmio.force-legacy=false \
    -append "ro root=/dev/vda swiotlb=262144" \
    -device virtio-blk-pci,drive=hd0,iommu_platform=on,disable-legacy=on,disable-modern=off \
    -drive if=none,format=raw,file=${DRIVE},id=hd0 \
    -device virtio-net-pci,netdev=net0,iommu_platform=on,disable-legacy=on,disable-modern=off \
    -netdev user,id=net0,net=192.168.100.1/24,dhcpstart=192.168.100.128,hostfwd=tcp::${HOST_PORT}-:22,hostfwd=tcp::4000-:80
    #-netdev user,id=net0,net=192.168.100.1/24,dhcpstart=192.168.100.128,hostfwd=tcp::${HOST_PORT}-:22

