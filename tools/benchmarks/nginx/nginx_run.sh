#!/bin/bash
#
#
ACE=ace
M='5G'
for i in {8..8}
do
    #echo -n "start $i "
    #s=`date +%s`
    if [ "$1" = "cvm" ]; then
        o=`../run_linux_vm_qemu.sh -m=${M} -s=${i} --daemonize`
    else
        o=`../run_linux_vm_qemu_regular.sh -m=${M} -s=${i} --daemonize`
    fi
    port=`echo $o | head -n 1 | awk '{printf $3}'`
    while true
    do
        ssh -p $port -q -o "StrictHostKeyChecking no" root@localhost exit
        retVal=$?
        if [ $retVal -eq 0 ]; then
            break
        fi
        sleep 1
    done
    #e=`date +%s`
    #echo "Elapsed: $(($e-$s))"
    ssh mvle@9.2.200.202 'rm /var/tmp/nginx.log'
    for x in {1..5}
    do
        ssh mvle@9.2.200.202 'ab -n 10000 -c 8 http://9.2.200.104:4000/ >> /var/tmp/nginx.log 2>&1'
    done
    scp mvle@9.2.200.202:/var/tmp/nginx.log results/nginx_${ACE}_${1}_${M}_${i}vcpu_1
    pkill qemu-system
    sleep 5
done
